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

/-- The secure-messaging render configuration `_root_.docsConfig`, plus `externalLinkCss`. -/
def docsConfig : RenderConfig :=
  let cfg := _root_.docsConfig
  let htmlConfig := cfg.toHtmlConfig
  { cfg with
    toHtmlConfig :=
      { htmlConfig with
        toHtmlAssets := htmlConfig.toHtmlAssets.combine { extraCss := [externalLinkCss] } } }

private partial def outputDir? : List String → Option System.FilePath
  | "--output" :: path :: _ => some path
  | _ :: rest => outputDir? rest
  | [] => none

/-- Verso writes the hover docs once, to `-verso-docs.json` at the root of the multi-page
output. Copy the file into every subdirectory, so that hover popups work on every page.
This copies the private helper of `SecureMessagingDocs.renderManual`. -/
private partial def copyHoverDocsToSubdirs (root : System.FilePath) : IO Unit := do
  let docsPath := root / "-verso-docs.json"
  unless ← docsPath.pathExists do
    return ()
  let docs ← IO.FS.readFile docsPath
  let rec visit (dir : System.FilePath) : IO Unit := do
    for entry in ← dir.readDir do
      if ← entry.path.isDir then
        IO.FS.writeFile (entry.path / "-verso-docs.json") docs
        visit entry.path
  visit root

/-- Render `manual` like `SecureMessagingDocs.renderManual`, but with `docsConfig`.
The blueprint data comes from the caller's environment through the auto-param `model`. -/
def renderManual (manual : Verso.Doc.Part Manual) (args : List String)
    (model : RenderModel := by exact blueprint_render_model%) : IO UInt32 := do
  let exitCode ← PreviewManifest.blueprintMainWithPreviewData
    manual
    args
    (extensionImpls := by exact extension_impls%)
    (config := docsConfig)
    (model := model)
  if exitCode == 0 then
    if let some out := outputDir? args then
      copyHoverDocsToSubdirs (out / "html-multi")
  pure exitCode

end SpqrBridgeDocs
