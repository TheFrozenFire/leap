import Tiny.A

/-- A's declarations only: compiled code that adds points, a proof by A's simp lemma. -/
def quad (p : Point) : Point := p + p + (p + p)

theorem quad_x (p : Point) : (quad p).x = p.x + p.x + (p.x + p.x) := by simp [quad]
