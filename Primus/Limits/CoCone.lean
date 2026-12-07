import Primus.Core.Category
import Primus.Core.Functor


variable {JJ CC: Cat}(F: Fun JJ CC)

abbrev IsCoCone{N}(π: ∀J, F J ⟶ N): Prop :=
  ∀{J₁ J₂}(f: J₁ ⟶ J₂), π J₂ ≪ F.onHom f = π J₁

@[ext]
structure CoConeOb: Sort _ where
  N: CC.Ob
  π J : F J ⟶ N
  comm: IsCoCone F π

attribute [simp] CoConeOb.comm


@[ext]
structure CoConeHom{F: Fun JJ CC}(X Y: CoConeOb F): Sort _ where
  h: X.N ⟶ Y.N
  fac J: h ≪ (X.π J) = Y.π J

attribute [simp] CoConeHom.fac


def coConeCat: Cat := {
  Ob := CoConeOb F,
  Hom := CoConeHom,
  id X := ⟨𝟙 X.N, by
    intro J
    rw [CC.left_id]
  ⟩
  compose g f := ⟨g.h ≪ f.h, by
    intro J
    rw [←CC.assoc, f.fac, g.fac]
  ⟩
  left_id f := by
    simp only [Cat.left_id]
  right_id f := by
    simp only [Cat.right_id]
  assoc h g f := by
    simp only [Cat.assoc]
}

@[simp] theorem coConeCatOb {F: Fun JJ CC}: CoConeOb F = (coConeCat F).Ob  := rfl
@[simp] theorem coConeCatHom{F: Fun JJ CC}: CoConeHom  = (coConeCat F).Hom := rfl
