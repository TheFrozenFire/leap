//! The module section of an artifact (`artifact::Section::Module`): a module's data besides its constants, records,
//! Lean entries and kernel section.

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
}
