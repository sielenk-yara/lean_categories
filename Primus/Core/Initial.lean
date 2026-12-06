import Primus.Core.Category
import Primus.Core.Isomorphism


structure IsInitial{CC: Cat}(I: CC.Ob): Sort _ where
  u X: I ⟶ X
  unique X g: g = u X

instance{CC: Cat}{I: CC.Ob}: Subsingleton (IsInitial I) where
  allEq H₁ H₂ := by
    let ⟨u₁, _⟩ := H₁
    let ⟨u₂, H⟩ := H₂
    congr
    funext X
    apply H

structure Cat.InitialOb(CC: Cat): Sort _ where
  I: CC.Ob
  isInitial: IsInitial I

abbrev Cat.InitialOb.u{CC: Cat}(I: CC.InitialOb) :=
  I.isInitial.u

abbrev Cat.InitialOb.unique{CC: Cat}(I: CC.InitialOb) :=
  I.isInitial.unique

attribute [coe] Cat.InitialOb.I
instance{CC}: Coe (Cat.InitialOb CC) CC.Ob where
  coe i := i.I

theorem Cat.InitialOb.hom_ext{CC: Cat}(I: CC.InitialOb){X: CC.Ob}
  (f₁ f₂: I ⟶ X): f₁ = f₂
:=
  Eq.trans (I.unique X f₁) (Eq.symm (I.unique X f₂))

@[ext]
theorem Cat.InitialOb.ext{CC: Cat}{A B: CC.InitialOb}:
  A.I = B.I → A = B
:= by
  let ⟨I, Ha⟩ := A
  let ⟨I', Hb⟩ := B
  simp
  intro H
  constructor
  . assumption
  . exact Subsingleton.helim (congrArg IsInitial H) Ha Hb

def Cat.InitialOb.iso{CC: Cat}(A B: CC.InitialOb):
  A.I ≅ B.I
:= {
  f := A.u B
  isIso := {
    inverse := B.u A
    inverse_f := A.hom_ext _ _
    f_inverse := B.hom_ext _ _
  }
}
