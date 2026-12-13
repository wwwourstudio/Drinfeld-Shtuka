# Prompts for every open task

Each file in this folder is a complete prompt for one task in ROADMAP.md. Paste the whole file into an AI coding agent that can run `lake build` on the repo (for example Claude Code in a terminal). The rules section is the same in every prompt, so each one stands alone.

Start with tasks that depend on nothing: **A1, A3, B1, C1**.

| Task | Title | Depends on | Prompt |
|---|---|---|---|
| A1 | Restricting to a chart keeps monomorphisms | Nothing | [A1.md](A1.md) |
| A2 | Cokernel on a leg ↔ IsLineOn on the chart | A1 optional | [A2.md](A2.md) |
| A3 | Vector bundles are quasi-coherent; rank carries over | Nothing | [A3.md](A3.md) |
| A4 | Package chart data as a GluedShtuka (SchemeShtuka → GluedShtuka) | A1, A2, A3 | [A4.md](A4.md) |
| B1 | Gluing sheaves of modules along an open cover (Zariski descent) | Nothing | [B1.md](B1.md) |
| B2 | GluedShtuka → SchemeShtuka | B1, A3 (for the vector-bundle condition) | [B2.md](B2.md) |
| B3 | The equivalence GluedShtuka ≃ SchemeShtuka | A4, B2 | [B3.md](B3.md) |
| C1 | Absolute Frobenius of a general 𝔽_q-scheme | Nothing | [C1.md](C1.md) |
| C2 | Pullback of shtukas along S' → S | C1 (or start with affine bases, which needs nothing) | [C2.md](C2.md) |
| C3 | The moduli prestack of shtukas | C2 | [C3.md](C3.md) |
| D1 | Glue the explicit rank-2 ℙ¹ shtuka into a SchemeShtuka | B2 | [D1.md](D1.md) |
| D2 | Rank-1 shtukas ↔ line bundles with L ≅ τ*L(zero − pole) | B3 helpful | [D2.md](D2.md) |
| D3 | Drinfeld modules give shtukas (sheaf level) | B2 helpful | [D3.md](D3.md) |
