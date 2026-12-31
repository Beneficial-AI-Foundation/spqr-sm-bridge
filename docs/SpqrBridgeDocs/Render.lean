import VersoManual
import VersoBlueprint
import SecureMessagingDocs.Visuals.Style

open Verso.Genre Manual
open Informal

namespace SpqrBridgeDocs

/-- Prose links to GitHub and `{ref}` links have no class, so the secure-messaging style leaves
them in the browser's default blue. Give them the slate color that secure-messaging uses for
its blueprint references. -/
def externalLinkCss : String := r#"
main :is(p, li, table.tabular) a:not([class]) {
  color: #556070;
  text-decoration-color: rgba(85, 96, 112, 0.35);
  text-underline-offset: 0.15em;
}
main :is(p, li, table.tabular) a:not([class]):hover {
  color: #1f2937;
  text-decoration-color: currentColor;
}
"#

/-- The green frame of the main results, as in the spqr-blueprint for its refinement theorems:
the theorems of section 2.2 and the main theorem or theorems of each section of chapter 3 that
has theorems. Other blocks state what the main results need. -/
def mainResultCss : String := r#"
[id="--informal-preview-bridge_code_correctness--statement"],
[id="--informal-preview-bridge_fips203_correctness--statement"],
[id="--informal-preview-bridge_rng_correctness--statement"],
[id="--informal-preview-bridge_decoder_sound--statement"],
[id="--informal-preview-bridge_obligations--statement"],
[id="--informal-preview-bridge_init_rel--statement"],
[id="--informal-preview-bridge_send_chunked--statement"],
[id="--informal-preview-bridge_receive_chunked--statement"],
[id="--informal-preview-bridge_budgeted_transfer--statement"],
[id="--informal-preview-bridge_code_obligations--statement"],
[id="--informal-preview-bridge_rng_scheme_exp--statement"] {
  border: 2px solid #1e6b3a !important;
  border-left-width: 8px !important;
  background: #f1f8f2 !important;
}
"#

/-- A `gameCell` of kind `pair` has the colors of a `game` cell, but it does not span the full
width. The cells of a grid with `pair` cells share one row, each as wide as its content. A cell
that does not fit wraps to the next row, so a narrow screen shows one cell per row. -/
def gamePairCss : String := r#"
.game-grid:has(> .game-cell[data-kind="pair"]) {
  display: flex;
  flex-wrap: wrap;
}
.game-grid > .game-cell[data-kind="pair"] {
  flex: 1 1 auto;
}
.game-grid:has(> .game-cell[data-kind="pair"]) > :not(.game-cell) {
  flex-basis: 100%;
}
"#

/-- The secure-messaging style clips a `gameCell` (`overflow: hidden`), and a KaTeX array does
not wrap. Let the body of a cell scroll sideways, so that a narrow screen shows every row. -/
def gameScrollCss : String := r#"
.game-cell-body > p {
  overflow-x: auto;
}
"#

/-- The secure-messaging render configuration `_root_.docsConfig`, plus `externalLinkCss`,
`mainResultCss`, `gamePairCss` and `gameScrollCss`. -/
def docsConfig : RenderConfig :=
  let cfg := _root_.docsConfig
  let htmlConfig := cfg.toHtmlConfig
  { cfg with
    toHtmlConfig :=
      { htmlConfig with
        toHtmlAssets := htmlConfig.toHtmlAssets.combine { extraCss := [externalLinkCss, mainResultCss, gamePairCss, gameScrollCss] } } }

end SpqrBridgeDocs
