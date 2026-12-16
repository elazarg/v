namespace V

/-- Both outcomes take the fallback, but the caller observes why. -/
inductive Refusal where
  | full
  | short
  deriving DecidableEq

instance : ToString Refusal where
  toString
    | .full => "full"
    | .short => "short"

end V
