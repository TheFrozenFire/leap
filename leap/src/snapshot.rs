//! Load an environment snapshot into an elaborator. Both the `leap-elab` binary and the `hot_path`
//! bench call this as `crate::load`.

/// Load the environment snapshot and its elaboration data.
pub fn load(env_dir: &str) -> crate::meta::Meta {
    load_from(std::path::Path::new(env_dir), None)
}

/// Like [`load`], resolving lazy `.oleap` dependency artifacts against `artifacts_dir`.
pub fn load_with_artifacts(env_dir: &str, artifacts_dir: &std::path::Path) -> crate::meta::Meta {
    load_from(std::path::Path::new(env_dir), Some(artifacts_dir))
}

fn load_from(dir: &std::path::Path, artifacts_dir: Option<&std::path::Path>) -> crate::meta::Meta {
    let (st, env, stamp) = crate::env::load_in(dir, artifacts_dir);
    let info = crate::info::Info::read(dir, stamp);
    let data_names = st.names.len() as u32;
    let mut m = crate::meta::Meta::new(st, env, info);
    m.data_names = data_names;
    m.initialize_instance_view();
    m.st.set_checkpoint();
    m
}
