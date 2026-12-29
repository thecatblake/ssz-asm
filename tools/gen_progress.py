#!/usr/bin/env python3
"""Draw the progress matrix of the README: docs/progress-{light,dark}.svg.

Rows are SSZ types, columns are the three operations; each cell has three marks:
assembly written, refinement proved, differential test against EthLib.
A mark is done (D), partial (P) or absent (-).
Usage: python3 tools/gen_progress.py
"""

OPS = ["serialize", "deserialize", "hash_tree_root"]
MARKS = ["asm", "proof", "test"]

FULL = "DDD DDD DDD"
# One procedure per type: everything proved end to end.
FIXED = [(name, FULL) for name in
         ["uint8", "uint16", "uint32", "uint64", "boolean", "Bytes32  (ByteVector[32])",
          "Checkpoint  {epoch: uint64, root: Bytes32}"]]
SHA = [("SHA-256 of two nodes  (ssz_hash_pair)", "--- --- DDD"),
       ("mix_in_length  (ssz_mix_in_length)", "--- --- DDD"),
       ("pack bytes into nodes and merkleize  (ssz_hash_tree_root_bytes)", "--- --- DDD"),
       ("merkleize: root of a bounded tree  (ssz_merkleize)", "--- --- DDD")]
# Types of any size, through ssz_serialize_bytes / ssz_merkleize / ssz_hash_pair.
ANY = [("ByteVector[N]  (Bytes4, Bytes20, Bytes48, Bytes96, …)", "DDD DDD DDD"),
       ("uint128, uint256", "DDD DDD DDD"),
       ("ByteList[N]", "DDD DDD DPD"),
       ("Bitvector[N]", "DPD --- DPD"),
       ("Bitlist[N]", "DPD --- DPD"),
       ("Vector[T, N]  (fixed-size T)", "DPD DPD DPD"),
       ("List[T, N]  (fixed-size T)", "DPD --- DPD"),
       ("Container of fixed-size fields", "DPD DPD DPD")]
NONE = [("variable-size elements and fields (offsets)", "--- --- ---"),
        ("Union, progressive and compatible types", "--- --- ---")]

THEMES = {
    "light": dict(bg="#ffffff", fg="#1f2328", mute="#656d76", line="#d0d7de",
                  done="#1a7f37", done_fg="#ffffff", part="#bf8700", part_fg="#ffffff",
                  todo="#f6f8fa", todo_fg="#8c959f"),
    "dark": dict(bg="#0d1117", fg="#e6edf3", mute="#8d96a0", line="#30363d",
                 done="#2ea043", done_fg="#0d1117", part="#d29922", part_fg="#0d1117",
                 todo="#161b22", todo_fg="#6e7681"),
}

LEFT, TOP, ROW, CELL, GAP, GROUP_GAP = 432, 96, 30, 46, 4, 22
FONT = "font-family=\"ui-sans-serif,-apple-system,'Segoe UI',Helvetica,Arial,sans-serif\""
MONO = "font-family=\"ui-monospace,SFMono-Regular,Menlo,Consolas,monospace\""

LEGEND = [
    "asm: x86-64 procedure written in Lean (Kraken syntax) and emitted to asm/ssz.s",
    "proof: refinement of EthLib's Ssz specification proved in Lean, no sorry, standard axioms only",
    "test: outputs equal to EthLib on every vector of the differential test (CI, x86-64)",
    "partial proof, serialize: the copy is proved; that the bytes held in memory are the encoding is a hypothesis",
    "partial proof, deserialize: the length check and the copy are proved; that every input of that length is valid is a hypothesis",
    "partial proof, hash_tree_root: packing, the tree and the length mix-in are proved against EthLib;",
    "    what the nodes of the type are (bits, element roots, field roots) and, for a list, the second call, are the caller's",
]


def cell_x(op, mark):
    return LEFT + op * (3 * (CELL + GAP) + GROUP_GAP) + mark * (CELL + GAP)


def draw(theme):
    c = THEMES[theme]
    width = cell_x(2, 2) + CELL + 24
    rows = len(FIXED) + len(SHA) + len(ANY) + len(NONE)
    height = TOP + rows * ROW + 3 * 42 + 44 + 16 * len(LEGEND) + 24
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" role="img" aria-label="Progress matrix">',
         f'<rect width="{width}" height="{height}" fill="{c["bg"]}"/>',
         f'<text x="24" y="34" {FONT} font-size="17" font-weight="600" fill="{c["fg"]}">'
         f'Progress</text>']
    for i, op in enumerate(OPS):
        x0 = cell_x(i, 0)
        o.append(f'<text x="{x0 + (3 * CELL + 2 * GAP) / 2}" y="62" text-anchor="middle" {MONO} '
                 f'font-size="13" font-weight="600" fill="{c["fg"]}">{op}</text>')
        for j, m in enumerate(MARKS):
            o.append(f'<text x="{cell_x(i, j) + CELL / 2}" y="84" text-anchor="middle" {FONT} '
                     f'font-size="11" fill="{c["mute"]}">{m}</text>')

    def box(x, y, state):
        cx, cy = x + CELL / 2, y + (ROW - 8) / 2
        if state == "D":
            o.append(f'<rect x="{x}" y="{y}" width="{CELL}" height="{ROW - 8}" rx="4" fill="{c["done"]}"/>')
            o.append(f'<path d="M{cx - 6} {cy} l4 4 l8 -9" fill="none" stroke="{c["done_fg"]}" '
                     f'stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"/>')
        elif state == "P":
            o.append(f'<rect x="{x}" y="{y}" width="{CELL}" height="{ROW - 8}" rx="4" fill="{c["part"]}"/>')
            o.append(f'<path d="M{cx - 7} {cy} h14" fill="none" stroke="{c["part_fg"]}" '
                     f'stroke-width="2.2" stroke-linecap="round" stroke-dasharray="4 4"/>')
        else:
            o.append(f'<rect x="{x + .5}" y="{y + .5}" width="{CELL - 1}" height="{ROW - 9}" rx="4" '
                     f'fill="{c["todo"]}" stroke="{c["line"]}" stroke-dasharray="3 3"/>')

    def group(title, rows, y, mute=False):
        o.append(f'<line x1="24" x2="{width - 24}" y1="{y + 5}" y2="{y + 5}" stroke="{c["line"]}"/>')
        o.append(f'<text x="24" y="{y + 26}" {FONT} font-size="11" font-weight="600" '
                 f'fill="{c["mute"]}">{title}</text>')
        y += 36
        for name, marks in rows:
            o.append(f'<text x="24" y="{y + 16}" {MONO} font-size="12.5" '
                     f'fill="{c["mute"] if mute else c["fg"]}">{name}</text>')
            for i, cell in enumerate(marks.split()):
                for j, state in enumerate(cell):
                    if not (title.startswith("BUILDING") and i < 2):
                        box(cell_x(i, j), y, state)
            y += ROW
        return y + 6

    y = TOP
    for name, marks in FIXED:
        o.append(f'<text x="24" y="{y + 16}" {MONO} font-size="12.5" fill="{c["fg"]}">{name}</text>')
        for i, cell in enumerate(marks.split()):
            for j, state in enumerate(cell):
                box(cell_x(i, j), y, state)
        y += ROW
    y = group("BUILDING BLOCKS", SHA, y)
    y = group("TYPES OF ANY SIZE  (built from the blocks above and ssz_serialize_bytes, ssz_deserialize_bytes / _bytelist)", ANY, y)
    y = group("NOT COVERED", NONE, y, mute=True)
    y += 12
    for k, (state, label) in enumerate([("D", "done"), ("P", "partial"), ("-", "not covered")]):
        box(24 + 130 * k, y, state)
        o.append(f'<text x="{24 + 130 * k + CELL + 10}" y="{y + 15}" {FONT} font-size="12" '
                 f'fill="{c["fg"]}">{label}</text>')
    for k, line in enumerate(LEGEND):
        o.append(f'<text x="24" y="{y + 46 + 16 * k}" {FONT} font-size="11.5" '
                 f'fill="{c["mute"]}" xml:space="preserve">{line}</text>')
    o.append("</svg>")
    return "\n".join(o) + "\n"


for theme in THEMES:
    with open(f"docs/progress-{theme}.svg", "w") as f:
        f.write(draw(theme))
