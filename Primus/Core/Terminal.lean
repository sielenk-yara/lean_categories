import Primus.Core.Category
import Primus.Core.Isomorphism

variable {CC: Cat}

@[ext]
structure IsTerminal(T: CC.Ob): Sort _ where
  u X: X ⟶ T
  unique{X} g: g = u X

instance{T: CC.Ob}: Subsingleton (IsTerminal T) where
  allEq H₁ H₂ := by
    let ⟨u₁, _⟩ := H₁
    let ⟨u₂, H⟩ := H₂
    ext X
    exact H _

structure Cat.TerminalOb(CC: Cat): Sort _ where
  T: CC.Ob
  isTerminal: IsTerminal T

variable (T: CC.TerminalOb)

abbrev Cat.TerminalOb.u: ∀ X, X ⟶ T.T :=
  T.isTerminal.u

abbrev Cat.TerminalOb.unique{X} g: g = T.u X :=
  T.isTerminal.unique g

attribute [coe] Cat.TerminalOb.T
instance: Coe CC.TerminalOb CC.Ob where
  coe t := t.T

theorem Cat.TerminalOb.hom_ext{X: CC.Ob}
  (f₁ f₂: X ⟶ T): f₁ = f₂
:=
  Eq.trans (T.unique f₁) (Eq.symm (T.unique f₂))

@[ext]
theorem Cat.TerminalOb.ext{A B: CC.TerminalOb}:
  A.T = B.T → A = B
:= by
  let ⟨T, Ha⟩ := A
  let ⟨T', Hb⟩ := B
  simp only [mk.injEq]
  intro H
  constructor
  · assumption
  · exact Subsingleton.helim (congrArg IsTerminal H) Ha Hb

def Cat.TerminalOb.iso(A B: CC.TerminalOb):
  A.T ≅ B.T
:= {
  f := B.u A
  isIso := {
    inverse := A.u B
    inverse_f := A.hom_ext _ _
    f_inverse := B.hom_ext _ _
  }
}
