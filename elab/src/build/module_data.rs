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
}
