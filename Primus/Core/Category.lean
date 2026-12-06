structure Cat.{m, n} : Type (max m n) where
  Ob: Sort m
  Hom: Ob → Ob → Sort n
  id(A:Ob): Hom A A
  compose{A B C: Ob}: Hom B C → Hom A B → Hom A C
  left_id {A B: Ob}(f: Hom A B): compose (id B) f = f
  right_id{A B: Ob}(f: Hom A B): compose f (id A) = f
  assoc{A B C D: Ob}(h: Hom C D)(g: Hom B C)(f: Hom A B):
         compose h (compose g f) = compose (compose h g) f

infixr:10 " ⟶ " => Cat.Hom _
notation "𝟙" => Cat.id _ _
infixl:80 " ≪ " => Cat.compose _

open Lean PrettyPrinter in
@[app_unexpander Cat.Hom]
def unexpandHom: Unexpander
  | `($_ $_ $A $B) => `($A ⟶ $B)
  | _ => throw ()

open Lean PrettyPrinter in
@[app_unexpander Cat.id]
def unexpandId: Unexpander
  | `($_ $_ $_) => `(𝟙)
  | _ => throw ()

open Lean PrettyPrinter in
@[app_unexpander Cat.compose]
def unexpandCatCompose: Unexpander
  | `($_ $_ $g $f) => `($g ≪ $f)
  | _ => throw ()


attribute [simp] Cat.left_id Cat.right_id Cat.assoc

instance{CC: Cat}: Trans CC.Hom CC.Hom CC.Hom where
  trans f g := g ≪ f


@[reducible] def Isomorphic{CC: Cat}(A B: CC.Ob): Prop :=
  ∃(f: A ⟶ B)(g: B ⟶ A), g ≪ f = 𝟙 ∧ f ≪ g = 𝟙

@[reducible] def Cat.IsSkeletal(CC: Cat): Prop :=
  ∀(A B: CC.Ob), Isomorphic A B → A = B

@[reducible] def Cat.IsThin(CC: Cat): Prop :=
  ∀(A B: CC.Ob)(f₁ f₂: A ⟶ B), f₁ = f₂


section MorphismProperties
  variable {CC: Cat}
  variable {A B: CC.Ob}
  variable (f: A ⟶ B)

  def IsMono: Prop :=
    ∀{X: CC.Ob}{g1 g2: X ⟶ A}, f ≪ g1 = f ≪ g2 → g1 = g2

  def IsEpi: Prop :=
    ∀{X: CC.Ob}{g1 g2: B ⟶ X}, g1 ≪ f = g2 ≪ f → g1 = g2

  def inverse(g: B ⟶ A): Prop :=
    g ≪ f = 𝟙 ∧ f ≪ g = 𝟙

  def IsSplitMono: Prop :=
    ∃(g: B ⟶ A), g ≪ f = 𝟙

  def IsSplitEpi: Prop :=
    ∃(g: B ⟶ A), f ≪ g = 𝟙

  def IsIso: Prop :=
    ∃(g: B ⟶ A), inverse f g


  theorem split_mono_to_mono: IsSplitMono f → IsMono f
  := by
    intro ⟨g, H1⟩ X g1 g2 H2
    rw [←CC.left_id g1, ←CC.left_id g2, ←H1, ←Cat.assoc, ←Cat.assoc, H2]

  theorem split_epi_to_epi: IsSplitEpi f → IsEpi f
  := by
    intro ⟨g, H1⟩ X g1 g2 H2
    rw [←CC.right_id g1, ←CC.right_id g2, ←H1, Cat.assoc, Cat.assoc, H2]

  theorem iso_to_isomorphic: IsIso f → Isomorphic A B
  := by
    intro ⟨g, ⟨H1, H2⟩⟩
    exists f
    exists g

end MorphismProperties
