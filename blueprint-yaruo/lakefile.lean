import Lake
open Lake DSL

-- The shared package directory holds Mathlib's build and the Verso books'
-- build, so dependencies that VersoBlueprint shares with them are pinned here
-- to their revisions; otherwise VersoBlueprint's shallower requirements win
-- and Mathlib or the books rebuild against other versions:
-- ProofWidgets and Plausible as Mathlib has them, and Verso, SubVerso,
-- verso-slides and illuminate at Verso v4.35.0-patch1, as the books in
-- manual/ use it and as the v4.35.0 branch of VersoBlueprint expects.
require «lean-geodesy» from ".."
require proofwidgets from git
  "https://github.com/leanprover-community/ProofWidgets4"@"df72b022e558978a1c50264cfc4d7fec86fa8e04"
require verso from git "https://github.com/leanprover/verso"@"v4.35.0-patch1"
require subverso from git
  "https://github.com/leanprover/subverso"@"892d6dc520270b5fb8c1291dd1b131e8c16255ed"
require «verso-slides» from git "https://github.com/leanprover/verso-slides"@"v4.35.0"
require plausible from git
  "https://github.com/leanprover-community/plausible"@"dfa4f38190d07c37e315953e08b90fe2d95b3c24"
require illuminate from git
  "https://github.com/leanprover/illuminate"@"f77493ba242e94f518b125ef2e538cd4ab0ca678"
-- The head of the v4.35.0 release branch of leanprover/verso-blueprint.
require VersoBlueprint from git
  "https://github.com/leanprover/verso-blueprint"@"7a1519102476aa270df2f309a2e340f46d7d16e1"

package LeanGeodesyBlueprintYaruo where
  packagesDir := "../.lake/packages"
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib LeanGeodesyBlueprintYaruo where
