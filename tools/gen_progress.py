#!/usr/bin/env python3
"""Draw the progress matrix of the README: docs/progress-{light,dark}.svg.

Rows are SSZ types, columns are the three operations; each cell has three marks:
assembly written, refinement proved, differential test against EthLib.
Usage: python3 tools/gen_progress.py
"""

IN_SCOPE = ["uint8", "uint16", "uint32", "uint64", "boolean", "Bytes32  (ByteVector[32])",
            "Checkpoint  {epoch: uint64, root: Bytes32}"]
OUT_OF_SCOPE = ["uint128, uint256", "Vector[T, N], List[T, N]", "Bitvector[N], Bitlist[N]",
                "ByteList[N], other ByteVector[N]", "other containers, Union, progressive"]
OPS = ["serialize", "deserialize", "hash_tree_root"]
MARKS = ["asm", "proof", "test"]

THEMES = {
    "light": dict(bg="#ffffff", fg="#1f2328", mute="#656d76", line="#d0d7de",
                  done="#1a7f37", done_fg="#ffffff", todo="#f6f8fa", todo_fg="#8c959f"),
    "dark": dict(bg="#0d1117", fg="#e6edf3", mute="#8d96a0", line="#30363d",
                 done="#2ea043", done_fg="#0d1117", todo="#161b22", todo_fg="#6e7681"),
}

LEFT, TOP, ROW, CELL, GAP, GROUP_GAP = 372, 96, 30, 46, 4, 22
FONT = "font-family=\"ui-sans-serif,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif\""
MONO = "font-family=\"ui-monospace,SFMono-Regular,Menlo,Consolas,monospace\""


def cell_x(op, mark):
    return LEFT + op * (3 * (CELL + GAP) + GROUP_GAP) + mark * (CELL + GAP)


def draw(theme):
    c = THEMES[theme]
    width = cell_x(2, 2) + CELL + 24
    rows = len(IN_SCOPE) + 1 + len(OUT_OF_SCOPE)
    height = TOP + rows * ROW + 3 * 14 + 128
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" role="img" '
         f'aria-label="Progress: {len(IN_SCOPE) * 9 + 3} of {len(IN_SCOPE) * 9 + 3} cells in scope done">',
         f'<rect width="{width}" height="{height}" fill="{c["bg"]}"/>',
         f'<text x="24" y="34" {FONT} font-size="17" font-weight="600" fill="{c["fg"]}">'
         f'Progress: {len(IN_SCOPE) * 9 + 3} / {len(IN_SCOPE) * 9 + 3} cells in scope</text>']
    for i, op in enumerate(OPS):
        x0 = cell_x(i, 0)
        o.append(f'<text x="{x0 + (3 * CELL + 2 * GAP) / 2}" y="62" text-anchor="middle" {MONO} '
                 f'font-size="13" font-weight="600" fill="{c["fg"]}">{op}</text>')
        for j, m in enumerate(MARKS):
            o.append(f'<text x="{cell_x(i, j) + CELL / 2}" y="84" text-anchor="middle" {FONT} '
                     f'font-size="11" fill="{c["mute"]}">{m}</text>')

    def box(x, y, done):
        if done:
            o.append(f'<rect x="{x}" y="{y}" width="{CELL}" height="{ROW - 8}" rx="4" fill="{c["done"]}"/>')
            cx, cy = x + CELL / 2, y + (ROW - 8) / 2
            o.append(f'<path d="M{cx - 6} {cy} l4 4 l8 -9" fill="none" stroke="{c["done_fg"]}" '
                     f'stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"/>')
        else:
            o.append(f'<rect x="{x + .5}" y="{y + .5}" width="{CELL - 1}" height="{ROW - 9}" rx="4" '
                     f'fill="{c["todo"]}" stroke="{c["line"]}" stroke-dasharray="3 3"/>')
            o.append(f'<text x="{x + CELL / 2}" y="{y + 15}" text-anchor="middle" {FONT} '
                     f'font-size="11" fill="{c["todo_fg"]}">–</text>')

    y = TOP
    for name in IN_SCOPE:
        o.append(f'<text x="24" y="{y + 16}" {MONO} font-size="12.5" fill="{c["fg"]}">{name}</text>')
        for i in range(3):
            for j in range(3):
                box(cell_x(i, j), y, True)
        y += ROW
    # SHA-256, used by hash_tree_root of the container and exported on its own.
    y += 14
    o.append(f'<line x1="24" x2="{width - 24}" y1="{y - 9}" y2="{y - 9}" stroke="{c["line"]}"/>')
    o.append(f'<text x="24" y="{y + 16}" {MONO} font-size="12.5" fill="{c["fg"]}">'
             f'SHA-256 of two nodes  (ssz_hash_pair)</text>')
    for j in range(3):
        box(cell_x(2, j), y, True)
    y += ROW + 14
    o.append(f'<line x1="24" x2="{width - 24}" y1="{y - 9}" y2="{y - 9}" stroke="{c["line"]}"/>')
    o.append(f'<text x="24" y="{y + 10}" {FONT} font-size="11" font-weight="600" '
             f'fill="{c["mute"]}">NOT COVERED</text>')
    y += 14 + 6
    for name in OUT_OF_SCOPE:
        o.append(f'<text x="24" y="{y + 16}" {MONO} font-size="12.5" fill="{c["mute"]}">{name}</text>')
        for i in range(3):
            for j in range(3):
                box(cell_x(i, j), y, False)
        y += ROW
    y += 16
    box(24, y, True)
    o.append(f'<text x="{24 + CELL + 10}" y="{y + 15}" {FONT} font-size="12" fill="{c["fg"]}">done</text>')
    box(150, y, False)
    o.append(f'<text x="{150 + CELL + 10}" y="{y + 15}" {FONT} font-size="12" fill="{c["fg"]}">not covered</text>')
    legend = ["asm: x86-64 procedure written in Lean (Kraken syntax) and emitted to asm/ssz.s",
              "proof: refinement of EthLib's Ssz specification proved in Lean, no sorry, standard axioms only",
              "test: outputs equal to EthLib on every vector of the differential test (CI, x86-64)"]
    for k, line in enumerate(legend):
        o.append(f'<text x="24" y="{y + 46 + 16 * k}" {FONT} font-size="11.5" fill="{c["mute"]}">{line}</text>')
    o.append("</svg>")
    return "\n".join(o) + "\n"


for theme in THEMES:
    with open(f"docs/progress-{theme}.svg", "w") as f:
        f.write(draw(theme))
