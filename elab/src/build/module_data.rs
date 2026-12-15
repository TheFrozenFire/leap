//! The module section of an artifact (`artifact::Section::Module`): a module's data besides its constants, records,
//! Lean entries and kernel section.

/// Uniform effective kernel checking limits recorded when every declaration in a source-built module shared
/// the same `(heartbeats, max_rec_depth)` budget. `None` on `ModuleData` means stand-in, legacy artifact, or
/// scoped per-declaration overrides, forcing Subcase 2b early cutoff to fall back to source elaboration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub(crate) struct KernelLimits {
    pub(crate) heartbeats: u64,
    pub(crate) max_rec_depth: u32,
}

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct ModuleData {
    pub(crate) imports: Vec<crate::parse::state::Import>,
    pub(crate) parser: serde_json::Value,
    pub(crate) visibility: serde_json::Value,
    /// The checked pairs of stock's and our auxiliary declarations.
    pub(crate) renames: Vec<(serde_json::Value, serde_json::Value)>,
    pub(crate) recursion: serde_json::Value,
    /// Names of partial definitions exported as axioms in this module (so `Zygote::install` needs no constant decode).
    #[serde(default)]
    pub(crate) partial_axioms: Vec<serde_json::Value>,
    /// Whether `Section::Entries` contains no mutable cells (avoids walking the entire section on install).
    #[serde(default)]
    pub(crate) entries_immutable: Option<bool>,
    /// Whether `Section::Ir` contains no mutable cells.
    #[serde(default)]
    pub(crate) ir_immutable: Option<bool>,
    /// Extension names present in `Section::Ir` (empty for modules with no IR).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) ir_exts: Option<Vec<String>>,
    /// Names of `Lean.IR.declMapExt` declarations in `Section::Ir` (so IR lookups map only the owning module).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) ir_decls: Option<Vec<String>>,
    /// Whether `Section::ColdEntries` contains no mutable cells.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) cold_entries_immutable: Option<bool>,
    /// Extension names present in `Section::ColdEntries` (empty for modules with no cold entries).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) cold_entries_exts: Option<Vec<String>>,
    /// Uniform effective kernel limits for Subcase 2b recheck; `None` forces source fallback.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) kernel_limits: Option<KernelLimits>,
}
