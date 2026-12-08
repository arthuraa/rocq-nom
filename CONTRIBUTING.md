# Style guidelines

- Lines are capped at 80 characters.

- Prefer MathComp general style guidelines, naming conventions and tactics.

- Lock definitions with `HB.lock` rather than `locked_with`, and unfold them
  with `foo.unlock`.  Since `HB.lock` cannot be used inside a section, close
  the section, lock the definition with the section variables as explicit
  parameters, and reopen it.

- Do not use `#[hnf]` on instances that build on a large existing instance,
  such as a derived order (e.g. `string`) or `.on` instances.  HB then
  normalizes the large instance, and unifying the result with instances
  obtained through other paths becomes very slow.  The regression tests in
  `tests/test.v` include timing-sensitive cases for this.
