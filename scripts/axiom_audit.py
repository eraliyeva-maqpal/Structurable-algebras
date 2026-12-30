"""Whole-project audit.

1. Every module under Structurable/ is reachable from the root `Structurable.lean` (else listed).
2. Text search for sorry / admit / axiom / native_decide / implemented_by / extern.
3. Every non-private `theorem`/`lemma` gets a `#print axioms`; the output is parsed and summarized
   per file.

Run:  python -I -X utf8 scripts/axiom_audit.py gen      -> writes AxiomsAll.lean
      lake env lean AxiomsAll.lean > axioms_out.txt
      python -I -X utf8 scripts/axiom_audit.py parse    -> scripts/axiom_audit.json + summary
"""
import os, re, sys, json

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
src = os.path.join(root, "Structurable")

def modname(path):
    rel = os.path.relpath(path, root).replace(os.sep, "/")
    return rel[:-5].replace("/", ".")

files = []
for d, _, fs in os.walk(src):
    for f in fs:
        if f.endswith(".lean"): files.append(os.path.join(d, f))
files.sort()
imports = {}
for p in files:
    imports[modname(p)] = re.findall(r"^(?:public )?import (Structurable\S*)", open(p, encoding="utf-8").read(), re.M)
rootimp = re.findall(r"^import (Structurable\S*)", open(os.path.join(root, "Structurable.lean"), encoding="utf-8").read(), re.M)
seen, stack = set(), list(rootimp)
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m); stack += imports.get(m, [])
notbuilt = sorted(set(imports) - seen)

BAD = re.compile(r"\bsorry\b|\badmit\b|^\s*(?:private |protected |noncomputable |unsafe )*axiom\b|native_decide|implemented_by|@\[extern")

def strip_comments(text):
    # remove block comments (nested) and line comments, keep line structure
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and text.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            out.append("\n" if text[i] == "\n" else " "); i += 1; continue
        if text.startswith("--", i):
            j = text.find("\n", i); j = n if j < 0 else j
            out.append(" " * (j - i)); i = j; continue
        if text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append(text[i:j + 1]); i = j + 1; continue
        out.append(text[i]); i += 1
    return "".join(out)

decls, bad = [], []
for p in files:
    raw = open(p, encoding="utf-8").read()
    code = strip_comments(raw)
    for ln, line in enumerate(code.split("\n"), 1):
        if BAD.search(line): bad.append((modname(p), ln, line.strip()))
    ns = []        # stack of (kind, name)
    for line in code.split("\n"):
        s = line.strip()
        m = re.match(r"namespace (\S+)", s)
        if m: ns.append(("ns", m.group(1))); continue
        m = re.match(r"(?:noncomputable )?section\b\s*(\S*)", s)
        if m and not s.startswith("section_"): ns.append(("sec", m.group(1))); continue
        m = re.match(r"end\b\s*(\S*)", s)
        if m and ns and line.startswith("end"):
            ns.pop(); continue
        m = re.match(r"(?:@\[[^\]]*\]\s*)?((?:private|protected|nonrec|noncomputable)\s+)*(theorem|lemma)\s+(\S+)", line)
        if m and not line.startswith(" "):
            if m.group(1) and "private" in m.group(1): continue
            name = m.group(3)
            if name.startswith("_root_."):
                full = name[7:]
            else:
                prefix = ".".join(x[1] for x in ns if x[0] == "ns")
                full = (prefix + "." if prefix else "") + name
            decls.append((modname(p), full))

if sys.argv[1:] == ["gen"]:
    with open(os.path.join(root, "AxiomsAll.lean"), "w", encoding="utf-8") as f:
        f.write("import Structurable\n\n")
        for m, d in decls:
            f.write(f"#print axioms {d}\n")
    print("modules:", len(imports), "in build:", len(seen), "not in build:", notbuilt)
    print("forbidden constructs:", bad)
    print("declarations:", len(decls))
elif sys.argv[1:] == ["parse"]:
    out = open(os.path.join(root, "axioms_out.txt"), encoding="utf-8", errors="replace").read()
    res = {}
    for m in re.finditer(r"'(.+?)' (depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", out):
        ax = [a.strip() for a in m.group(3).split(",")] if m.group(3) is not None else []
        res[m.group(1)] = ax
    errs = re.findall(r"^.*error.*$", out, re.M)
    std = {"propext", "Classical.choice", "Quot.sound"}
    perfile = {}
    missing = []
    for mod, d in decls:
        pf = perfile.setdefault(mod, {"n": 0, "std": 0, "nonstd": []})
        if d not in res:
            missing.append(d); continue
        pf["n"] += 1
        if set(res[d]) <= std: pf["std"] += 1
        else: pf["nonstd"].append((d, res[d]))
    json.dump({"perfile": perfile, "missing": missing, "errors": errs, "notbuilt": notbuilt, "bad": bad},
              open(os.path.join(root, "scripts", "axiom_audit.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print("printed:", len(res), "declared:", len(decls), "not found:", len(missing), missing[:10])
    print("errors:", len(errs), errs[:5])
    print("nonstandard:", sum(len(v["nonstd"]) for v in perfile.values()))
    for mod, v in sorted(perfile.items()):
        print(f"{mod}\t{v['n']}\t{v['std']}\t{len(v['nonstd'])}")
