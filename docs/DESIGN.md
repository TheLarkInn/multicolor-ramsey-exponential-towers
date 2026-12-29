# Design

This file records the visual system of the site in `docs/`. It describes what is built.

## World

A color printer's proof sheet. Each color class of an edge coloring is a plate with its own ink. Plates overlap by multiplication, and registration marks show where they belong. The ground is rag vellum. Two sections sit on full fields of ink, and the page closes on a dark sheet for the technical record.

## Color

| Token | Value | Use |
|---|---|---|
| `--vellum` | `#F6F1E7` | page ground |
| `--vellum-lit` | `#FCF9F2` | inputs, pressed controls |
| `--vellum-deep` | `#EBE3D3` | hover |
| `--ink` | `#1B1F3B` | text, primary buttons |
| `--ink-soft` | `#4A4C66` | secondary text |
| `--vermilion` | `#C4341C` | first ink, link underline, focus |
| `--cobalt` | `#1F4E9E` | second ink |
| `--viridian` | `#13705A` | third ink, passed checks |
| `--amber` | `#C98A12` | fourth ink, drawing only |
| `--violet` | `#6A3D9A` | fifth ink |
| `--field-cobalt` | `#16315F` | growth section |
| `--field-viridian` | `#0E4338` | hypergraph section |
| `--sheet` | `#161A31` | verification section |

Inks carry meaning. In drawings an ink is a color class. In the ledger an ink is a standing. An icon and a label always accompany the ink.

## Type

Cormorant Garamond for headings, Newsreader for text, IBM Plex Mono for code and for binary strings. All three are served from `fonts/`. Mathematics is set by KaTeX 0.16.11 from `vendor/katex/`.

## Motion

One authored movement: the three hero plates slide out of register when the page opens. With `prefers-reduced-motion: reduce` they start in their resting position. Every other change follows a control.

## Drawings

All figures are computed from the colorings. The vertex order is the residue order. Nothing is decorative data.

## Icons

Eleven symbols in one inline SVG sprite, 24-unit grid, 1.7-unit stroke, round caps.
