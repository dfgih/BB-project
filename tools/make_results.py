#!/usr/bin/env python3
"""Build results.html from a results bundle stored in results/<date>/.

  python3 tools/make_results.py > results.html

The page lists every lower bound in the bundle's RESULTS.md with its machine table, proof and
Lean coverage (from MACHINES.md), the bundle's credits, and what OpenBeaver re-ran itself
(recorded in results/<date>/OPENBEAVER-CHECK.md).
"""
import html, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent.parent
BUNDLES = sorted(p for p in (ROOT / "results").iterdir() if p.is_dir())
B = BUNDLES[-1]
DATE = B.name
GH = f"https://github.com/gamer6969795/BB-project/blob/main/results/{DATE}/"


def link(url):
    if re.match(r"https?://", url): return url
    if url.startswith("#"): return url
    return GH + url


def inline(s):
    """minimal Markdown inline: code, links, bold; keep $math$ for KaTeX"""
    out, i = [], 0
    parts = re.split(r"(\$[^$]+\$|`[^`]+`)", s)
    for p in parts:
        if p.startswith("$") and p.endswith("$") and len(p) > 1:
            out.append(html.escape(p, quote=False))
        elif p.startswith("`") and p.endswith("`") and len(p) > 1:
            out.append(f"<code>{html.escape(p[1:-1])}</code>")
        else:
            t = html.escape(p, quote=False)
            t = re.sub(r"\[([^\]]+)\]\(([^)]+)\)", lambda m: f'<a href="{html.escape(link(m.group(2)))}">{m.group(1)}</a>', t)
            t = re.sub(r"\*\*([^*]+)\*\*", r"<b>\1</b>", t)
            out.append(t)
    return "".join(out)


def machines():
    """MACHINES.md -> {short hash: (title, table string, lean note)}"""
    txt = (B / "MACHINES.md").read_text()
    res = {}
    for m in re.finditer(r'<a id="machine-([0-9a-f]{8})"></a>\s*\n\s*## ([^\n]+)\n(.*?)(?=<a id="machine-|\Z)', txt, re.S):
        h, title, body = m.groups()
        tbl = re.search(r"```text\n(.*?)\n```", body, re.S)
        note = re.search(r"\[Ordinary proof\]\([^)]+\)\.\s*([^\n]+)", body)
        info = re.search(r"\n(\d+ states?[^\n]*)\n", body)
        res[h] = (title.strip(), tbl.group(1).strip() if tbl else "", note.group(1).strip() if note else "", info.group(1).strip() if info else "")
    return res


def lean_badge(note):
    n = note.lower()
    if n.startswith("whole-machine lean theorem"): return '<span class="pill ok">Lean: whole machine</span>'
    if "finite-path premise" in n: return '<span class="pill cond">Lean: conditional</span>'
    return '<span class="pill none">written proof</span>'


def tables():
    txt = (B / "RESULTS.md").read_text()
    M = machines()
    sections = []
    for sec in re.split(r"\n## ", txt)[1:]:
        title, rest = sec.split("\n", 1)
        intro = "\n".join(l for l in rest.split("\n") if l.strip() and not l.startswith("|")).strip()
        rows = [l for l in rest.split("\n") if l.startswith("|")][2:]
        trs = []
        for r in rows:
            c = [x.strip() for x in r.strip("|").split("|")]
            budget, table, bound, proof = c[0], c[1], c[2], c[3]
            h = re.search(r"\[([0-9a-f]{8})\]", table).group(1)
            t, s, note, info = M.get(h, ("", "", "", ""))
            trs.append(f'''<tr><td class="b">{inline(budget)}</td><td class="bound">{inline(bound)}</td>
<td><details><summary><code>{h}</code></summary><code class="tm">{html.escape(s)}</code><div class="small">{html.escape(info)}</div></details></td>
<td>{inline(proof)}</td><td>{lean_badge(note)}</td></tr>''')
        sections.append(f'''<h2>{html.escape(title)}</h2><p>{inline(intro)}</p>
<div class="scroll"><table class="res"><thead><tr><th>Budget</th><th>Lower bound</th><th>Machine</th><th>Proof</th><th>Checked by</th></tr></thead>
<tbody>{"".join(trs)}</tbody></table></div>''')
    return "\n".join(sections)


def md_block(name):
    """render a short Markdown file (paragraphs and lists) after its first heading"""
    out = []
    for para in (B / name).read_text().split("\n\n")[1:]:
        p = para.strip()
        if not p: continue
        if p.startswith("- "):
            out.append("<ul>" + "".join(f"<li>{inline(l[2:])}</li>" for l in p.split("\n") if l.startswith("- ")) + "</ul>")
        elif p.startswith("#"):
            out.append(f"<h3>{inline(p.lstrip('#').strip())}</h3>")
        else:
            out.append(f"<p>{inline(p)}</p>")
    return "\n".join(out)


check = (B / "OPENBEAVER-CHECK.md")
check_html = md_block("OPENBEAVER-CHECK.md") if check.exists() else ""

print(f'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>Results · OpenBeaver</title>
<meta name="description" content="New Busy Beaver lower bounds ({DATE}): machines, proofs, Lean coverage and credits.">
<meta property="og:title" content="Results · OpenBeaver">
<meta property="og:image" content="https://gamer6969795.github.io/BB-project/assets/share.png">
<link rel="preconnect" href="https://fonts.googleapis.com">
<link href="https://fonts.googleapis.com/css2?family=Archivo:wght@500;800&family=IBM+Plex+Sans:wght@400;600&family=IBM+Plex+Mono:wght@500&display=swap" rel="stylesheet">
<link rel="stylesheet" href="assets/page.css">
<link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css">
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js"></script>
<script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js"
  onload="renderMathInElement(document.body,{{delimiters:[{{left:'$',right:'$',display:false}}],throwOnError:false}})"></script>
<style>
.res{{width:100%;border-collapse:collapse;margin:14px 0 8px;background:var(--card,#fff);font-size:15px}}
.res th,.res td{{padding:10px 12px;border-bottom:1px solid var(--line,#dde3ee);text-align:left;vertical-align:top}}
.res th{{font-size:13px;color:var(--mute,#5b6577);font-weight:600}}
.res td.b{{white-space:nowrap;font-weight:600}}
.res td.bound{{min-width:16em}}
.res details summary{{cursor:pointer}}
.res code.tm{{display:block;white-space:normal;word-break:break-all;font-size:12.5px;margin:6px 0 2px}}
.scroll{{overflow-x:auto}}
.pill{{display:inline-block;padding:2px 9px;border-radius:999px;font-size:12.5px;font-weight:600;white-space:nowrap}}
.pill.ok{{background:#dff3e8;color:#1d6b46}}.pill.cond{{background:#fdf0d5;color:#87600f}}.pill.none{{background:#eceff4;color:#4b5567}}
.small{{font-size:13px;color:var(--mute,#5b6577)}}
.box{{border:1px solid var(--line,#dde3ee);border-radius:14px;padding:16px 20px;margin:18px 0;background:var(--card,#fff)}}
</style>
</head>
<body>
<header><nav class="nav">
  <a class="logo" href="index.html"><svg width="30" height="30" viewBox="0 0 30 30" aria-hidden="true"><rect x="2" y="2" width="26" height="26" rx="7" fill="#1f5fd6"/><path d="M8 20c2-7 4-10 7-10s5 3 7 10" fill="none" stroke="#fff" stroke-width="2.6" stroke-linecap="round"/><circle cx="12" cy="15" r="1.6" fill="#fff"/><circle cx="18" cy="15" r="1.6" fill="#fff"/><rect x="13" y="19" width="4" height="4" rx="1" fill="#fff"/></svg>OpenBeaver</a>
  <a class="l" href="explain.html">What is it?</a><a class="l" href="index.html#board">Board</a><a class="l" href="results.html" aria-current="page">Results</a><a class="l" href="library.html">Definitions</a><a class="l" href="checks.html">How results are checked</a><a class="l" href="https://github.com/gamer6969795/BB-project/issues/new?template=message.yml">Message me</a><a class="l" href="https://github.com/gamer6969795/BB-project">GitHub</a>
</nav></header>

<section class="hero"><div class="wrap">
  <h1>Results</h1>
  <p>New lower bounds for Busy Beaver variants, {DATE}: champion machines for 17 state-and-symbol sizes and 17 instruction budgets, each with its proof. Constructed by GPT-6.3 Astra, building on work by Pavel Kropitz, Shawn Ligocki, rorogamin, hzyhhzy, maxilism, ctpoyo, Loader3229, Jacobzheng and others (see Credits below).</p>
</div></section>

<main class="page">
<div class="box">
<h3>What is checked, and how</h3>
{check_html}
<p class="small">Full bundle with every proof, checker and Lean source: <a href="https://github.com/gamer6969795/BB-project/tree/main/results/{DATE}">results/{DATE}</a>. Verification guide: <a href="{GH}VERIFICATION.md">VERIFICATION.md</a>. Notation (the growth hierarchies $f_\\alpha$ and $F_\\alpha$): <a href="{GH}NOTATION.md">NOTATION.md</a>. Earlier records compared: <a href="{GH}SOURCES.md">SOURCES.md</a>.</p>
</div>

{tables()}

<h2>Credits</h2>
{md_block("CREDITS.md")}

<h2>Related work on this site</h2>
<p>The same bundle includes an analysis of Wily Coyote's cell streams: an explicit period and a deadline for each cell's first signal. It is now on the board as tasks WC-146 to WC-150 (<a href="index.html#WC-149">WC-149 is the core with a finite time window per cell</a>).</p>
</main>
</body>
</html>''')
