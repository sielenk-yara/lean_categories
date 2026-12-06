import Primus.Core.Category
import Primus.Core.Isomorphism

variable {CC: Cat}

@[ext]
structure IsInitial(I: CC.Ob): Sort _ where
  u X: I ⟶ X
  unique{X} g: g = u X

instance{I: CC.Ob}: Subsingleton (IsInitial I) where
  allEq H₁ H₂ := by
    let ⟨u₁, _⟩ := H₁
    let ⟨u₂, H⟩ := H₂
    ext X
    exact H _

structure Cat.InitialOb(CC: Cat): Sort _ where
  I: CC.Ob
  isInitial: IsInitial I

variable (I: CC.InitialOb)

abbrev Cat.InitialOb.u: ∀ X, I.I ⟶ X :=
  I.isInitial.u

abbrev Cat.InitialOb.unique{X} g: g = I.u X :=
  I.isInitial.unique g

attribute [coe] Cat.InitialOb.I
instance: Coe CC.InitialOb CC.Ob where
  coe i := i.I

theorem Cat.InitialOb.hom_ext{X: CC.Ob}
  (f₁ f₂: I ⟶ X): f₁ = f₂
:=
  Eq.trans (I.unique f₁) (Eq.symm (I.unique f₂))

@[ext]
theorem Cat.InitialOb.ext{A B: CC.InitialOb}:
  A.I = B.I → A = B
:= by
  let ⟨I, Ha⟩ := A
  let ⟨I', Hb⟩ := B
  simp
  intro H
  constructor
  . assumption
  . exact Subsingleton.helim (congrArg IsInitial H) Ha Hb

def Cat.InitialOb.iso(A B: CC.InitialOb):
  A.I ≅ B.I
:= {
  f := A.u B
  isIso := {
    inverse := B.u A
    inverse_f := A.hom_ext _ _
    f_inverse := B.hom_ext _ _
  }
}
