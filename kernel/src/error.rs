use std::fmt;

#[derive(Debug)]
pub enum Error {
    Invalid(String),
    Unsupported(String),
}
impl Error {
    pub fn context(self, prefix: &str) -> Self {
        match self {
            Self::Invalid(message) => Self::Invalid(format!("{prefix}: {message}")),
            Self::Unsupported(message) => Self::Unsupported(format!("{prefix}: {message}")),
        }
    }
    pub fn exit_code(&self) -> i32 {
        match self {
            Self::Invalid(_) => 1,
            Self::Unsupported(_) => 2,
        }
    }
}
impl From<String> for Error {
    fn from(message: String) -> Self {
        Self::Invalid(message)
    }
}
impl From<&str> for Error {
    fn from(message: &str) -> Self {
        Self::Invalid(message.into())
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Invalid(message) | Self::Unsupported(message) => message.fmt(f),
        }
    }
}
