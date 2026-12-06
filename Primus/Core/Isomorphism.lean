import Primus.Core.Category


structure IsIso{CC: Cat}{A B: CC.Ob}(f: A ⟶ B): Sort _ where
  inverse: B ⟶ A
  inverse_f : inverse ≪ f = 𝟙
  f_inverse : f ≪ inverse = 𝟙

instance{CC: Cat}{A B: CC.Ob}(f: A ⟶ B): Subsingleton (IsIso f) where
  allEq H₁ H₂ := by
    let ⟨i₁, H₁₁, H₁₂⟩ := H₁
    let ⟨i₂, H₂₁, H₂₂⟩ := H₂
    congr
    rw [←CC.right_id i₂, ←H₁₂, Cat.assoc, H₂₁, Cat.left_id]


structure Cat.Iso(CC: Cat)(A B: CC.Ob): Sort _ where
  f: A ⟶ B
  isIso: IsIso f

infixr:10 " ≅ " => Cat.Iso _

open Lean PrettyPrinter in
@[app_unexpander Cat.Iso]
def unexpandIso: Unexpander
  | `($_ $_ $A $B) => `($A ≅ $B)
  | _ => throw ()


abbrev Cat.Iso.g{CC: Cat}{A B: CC.Ob}(f: A ≅ B) := f.isIso.inverse
abbrev Cat.Iso.gf_is_id{CC: Cat}{A B: CC.Ob}(f: A ≅ B) := f.isIso.inverse_f
abbrev Cat.Iso.fg_is_id{CC: Cat}{A B: CC.Ob}(f: A ≅ B) := f.isIso.f_inverse


def Cat.Iso.inverse{CC: Cat}{A B: CC.Ob}(i: A ≅ B): B ≅ A :=
  ⟨i.g, ⟨i.f, i.fg_is_id, i.gf_is_id⟩⟩

def Cat.Iso.compose{CC: Cat}{A B C: CC.Ob}:
  (B ≅ C) → (A ≅ B) → (A ≅ C)
:= by
  intros g f
  refine ⟨g.f ≪ f.f, f.g ≪ g.g, ?_, ?_ ⟩
  · apply Eq.trans (b := f.g ≪ (g.g ≪ g.f) ≪ f.f)
    · simp only [Cat.assoc]
    · rw [g.gf_is_id, Cat.right_id, f.gf_is_id]
  · apply Eq.trans (b := g.f ≪ (f.f ≪ f.g) ≪ g.g)
    · simp only [Cat.assoc]
    · rw [f.fg_is_id, Cat.right_id, g.fg_is_id]

@[ext]
theorem Cat.Iso.ext{CC: Cat}{A B: CC.Ob}{i₁ i₂: A ≅ B}:
  i₁.f = i₂.f → i₁ = i₂
:= by
  let ⟨f₁, ⟨g₁, Hfg₁, Hgf₁⟩⟩ := i₁
  let ⟨f₂, ⟨g₂, Hfg₂, Hgf₂⟩⟩ := i₂
  simp only [mk.injEq]
  intro H1
  and_intros
  · assumption
  · subst H1
    apply Subsingleton.helim rfl

theorem Cat.Iso.is_mono{CC: Cat}{A B: CC.Ob}(i: A ≅ B):
  IsMono i.f
:= by
  intros C g₁ g₂ H1
  rw [←CC.left_id g₁, ←i.gf_is_id, ←Cat.assoc, H1, Cat.assoc, i.gf_is_id, CC.left_id g₂]

theorem Cat.Iso.is_epi{CC: Cat}{A B: CC.Ob}(i: A ≅ B):
  IsEpi i.f
:= by
  intros C g₁ g₂ H1
  rw [←CC.right_id g₁, ←i.fg_is_id, Cat.assoc, H1, ←Cat.assoc, i.fg_is_id, CC.right_id g₂]


def id_as_iso{CC: Cat}(A: CC.Ob): A ≅ A :=
  ⟨𝟙, ⟨𝟙, CC.left_id _, CC.left_id _⟩⟩

def eq_as_iso{CC: Cat}{A B: CC.Ob}(H: A = B): A ≅ B :=
  match H with
  | rfl => id_as_iso A


def Cat.Iso.of_split_mono{CC: Cat}{A B: CC.Ob}(f: A ⟶ B)(g: B ⟶ A):
  g ≪ f = 𝟙 → IsEpi f → CC.Iso A B
:= by
  intro H1 H2
  refine ⟨f, g, H1, H2 ?_⟩
  rw [←Cat.assoc, H1]
  simp only [Cat.right_id, Cat.left_id]

def Cat.Iso.of_split_epi{CC: Cat}{A B: CC.Ob}(f: A ⟶ B)(g: B ⟶ A):
  f ≪ g = 𝟙 → IsMono f → CC.Iso A B
:= by
  intro H1 H2
  refine ⟨f, g, H2 ?_, H1⟩
  rw [Cat.assoc, H1]
  simp only [Cat.right_id, Cat.left_id]

def id_is_iso{CC: Cat}(A: CC.Ob): IsIso (A:=A) 𝟙 :=
  ⟨𝟙, Cat.left_id _ _, Cat.left_id _ _⟩


abbrev Cat.Iso.refl{CC: Cat} := @id_as_iso CC
abbrev Cat.Iso.symm{CC: Cat} := @Cat.Iso.inverse CC
abbrev Cat.Iso.trans{CC: Cat}{A B C} f g := @Cat.Iso.compose CC A B C g f

instance{CC: Cat}: Trans CC.Iso CC.Iso CC.Iso where
  trans := Cat.Iso.trans


def split_mono_epi_to_iso{CC: Cat}{A B: CC.Ob}(f: A ⟶ B):
  IsSplitMono f → IsEpi f → IsIso f
:=
  λ ⟨g, H1⟩ H2 => (Cat.Iso.of_split_mono f g H1 H2).isIso

def split_epi_mono_to_iso{CC: Cat}{A B: CC.Ob}(f: A ⟶ B):
  IsSplitEpi f → IsMono f → IsIso f
:=
  λ ⟨g, H1⟩ H2 => (Cat.Iso.of_split_epi f g H1 H2).isIso
