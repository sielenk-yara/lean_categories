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

structure InitialObject(CC: Cat): Sort _ where
  I: CC.Ob
  isInitial: IsInitial I

abbrev InitialObject.u{CC: Cat}(I: InitialObject CC) :=
  I.isInitial.u

abbrev InitialObject.unique{CC: Cat}(I: InitialObject CC) :=
  I.isInitial.unique

attribute [coe] InitialObject.I
instance{CC}: Coe (InitialObject CC) CC.Ob where
  coe i := i.I

theorem InitialObject.hom_ext{CC: Cat}(I: InitialObject CC){X: CC.Ob}
  (f₁ f₂: I ⟶ X): f₁ = f₂
:=
  Eq.trans (I.unique X f₁) (Eq.symm (I.unique X f₂))

@[ext]
theorem InitialObject.ext{CC: Cat}{A B: InitialObject CC}:
  A.I = B.I → A = B
:= by
  let ⟨I, Ha⟩ := A
  let ⟨I', Hb⟩ := B
  simp
  intro H
  constructor
  . assumption
  . subst H
    apply Subsingleton.helim rfl


structure IsTerminal{CC: Cat}(T: CC.Ob): Sort _ where
  u X: X ⟶ T
  unique X g: g = u X

instance{CC: Cat}{T: CC.Ob}: Subsingleton (IsTerminal T) where
  allEq H₁ H₂ := by
    let ⟨u₁, _⟩ := H₁
    let ⟨u₂, H⟩ := H₂
    congr
    funext X
    apply H

structure TerminalObject(CC: Cat): Sort _ where
  T: CC.Ob
  isTerminal: IsTerminal T

abbrev TerminalObject.u{CC: Cat}(T: TerminalObject CC) :=
  T.isTerminal.u

abbrev TerminalObject.unique{CC: Cat}(T: TerminalObject CC) :=
  T.isTerminal.unique

attribute [coe] TerminalObject.T
instance{CC}: Coe (TerminalObject CC) CC.Ob where
  coe t := t.T

theorem TerminalObject.hom_ext{CC: Cat}(T: TerminalObject CC){X: CC.Ob}
  (f₁ f₂: X ⟶ T): f₁ = f₂
:=
  Eq.trans (T.unique X f₁) (Eq.symm (T.unique X f₂))

@[ext]
theorem TerminalObject.ext{CC: Cat}{A B: TerminalObject CC}:
  A.T = B.T → A = B
:= by
  let ⟨T, ha, Ha⟩ := A
  let ⟨T', hb, Hb⟩ := B
  simp only [mk.injEq]
  intro H
  constructor
  · assumption
  · subst H
    apply Subsingleton.helim rfl


structure Cat.Iso(CC: Cat)(A B: CC.Ob) : Sort _ where
  f: A ⟶ B
  g: B ⟶ A
  gf_is_id : g ≪ f = 𝟙
  fg_is_id : f ≪ g = 𝟙

infixr:10 " ≅ " => Cat.Iso _

open Lean PrettyPrinter in
@[app_unexpander Cat.Iso]
def unexpandIso: Unexpander
  | `($_ $_ $A $B) => `($A ≅ $B)
  | _ => throw ()


def Cat.Iso.inverse{CC: Cat}{A B: CC.Ob}:
  (A ≅ B) → (B ≅ A)
:= by
  intro ⟨f, g, H1, H2⟩
  exact ⟨g, f, H2, H1⟩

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
  let ⟨f₁, g₁, Hfg₁, Hgf₁⟩ := i₁
  let ⟨f₂, g₂, Hfg₂, Hgf₂⟩ := i₂
  simp only [mk.injEq]
  intro H1
  subst H1
  and_intros
  . rfl
  . rw [←CC.left_id g₁, ←Hfg₂, ←Cat.assoc, Hgf₁, Cat.right_id]


def InitialObject.iso{CC: Cat}(A B: InitialObject CC):
  A.I ≅ B.I
:= {
  f := A.u B
  g := B.u A
  gf_is_id := A.hom_ext _ _
  fg_is_id := B.hom_ext _ _
}

def TerminalObject.iso{CC: Cat}(A B: TerminalObject CC):
  A.T ≅ B.T
:= {
  f := B.u A
  g := A.u B
  gf_is_id := A.hom_ext _ _
  fg_is_id := B.hom_ext _ _
}


@[reducible] def isomorphic{CC: Cat}(A B: CC.Ob): Prop :=
  ∃(f: A ⟶ B)(g: B ⟶ A), g ≪ f = 𝟙 ∧ f ≪ g = 𝟙

@[reducible] def skeletal(CC: Cat): Prop :=
  ∀(A B: CC.Ob), isomorphic A B → A = B

@[reducible] def thin(CC: Cat): Prop :=
  ∀(A B: CC.Ob)(f₁ f₂: A ⟶ B), f₁ = f₂


section MorphismProperties
  variable {CC: Cat}
  variable {A B: CC.Ob}
  variable (f: CC.Hom A B)

  def mono: Prop :=
    ∀{X: CC.Ob}{g1 g2: X ⟶ A}, f ≪ g1 = f ≪ g2 → g1 = g2

  def epi: Prop :=
    ∀{X: CC.Ob}{g1 g2: B ⟶ X}, g1 ≪ f = g2 ≪ f → g1 = g2

  def inverse(g: B ⟶ A): Prop :=
    g ≪ f = 𝟙 ∧ f ≪ g = 𝟙

  def splitMono: Prop :=
    ∃(g: B ⟶ A), g ≪ f = 𝟙

  def splitEpi: Prop :=
    ∃(g: B ⟶ A), f ≪ g = 𝟙

  def iso: Prop :=
    ∃(g: B ⟶ A), inverse f g

end MorphismProperties


theorem Cat.Iso.is_mono{CC: Cat}{A B: CC.Ob}(i: A ≅ B):
  mono i.f
:= by
  intros C g₁ g₂ H1
  rw [←CC.left_id g₁, ←i.gf_is_id, ←Cat.assoc, H1, Cat.assoc, i.gf_is_id, CC.left_id g₂]

theorem Cat.Iso.is_epi{CC: Cat}{A B: CC.Ob}(i: A ≅ B):
  epi i.f
:= by
  intros C g₁ g₂ H1
  rw [←CC.right_id g₁, ←i.fg_is_id, Cat.assoc, H1, ←Cat.assoc, i.fg_is_id, CC.right_id g₂]

theorem Cat.Iso.is_iso{CC: Cat}{A B: CC.Ob}(i: A ≅ B):
  iso i.f
:=
  ⟨i.g, i.gf_is_id, i.fg_is_id⟩


theorem split_mono_to_mono{CC: Cat}{A B: CC.Ob}(f: A ⟶ B):
  splitMono f → mono f
:= by
  intro ⟨g, H1⟩ X g1 g2 H2
  rw [←CC.left_id g1, ←CC.left_id g2, ←H1, ←Cat.assoc, ←Cat.assoc, H2]

theorem split_epi_to_epi{CC: Cat}{A B: CC.Ob}(f: A ⟶ B):
  splitEpi f → epi f
:= by
  intro ⟨g, H1⟩ X g1 g2 H2
  rw [←CC.right_id g1, ←CC.right_id g2, ←H1, Cat.assoc, Cat.assoc, H2]

theorem iso_to_isomorphic{CC: Cat}{A B: CC.Ob}(f: CC.Hom A B):
  iso f → isomorphic A B
:= by
  intro ⟨g, ⟨H1, H2⟩⟩
  exists f
  exists g

def id_as_iso{CC: Cat}(A: CC.Ob): A ≅ A :=
  ⟨CC.id A, CC.id A, CC.left_id _, CC.left_id _⟩

def eq_as_iso{CC: Cat}{A B: CC.Ob}(H: A = B): A ≅ B :=
  match H with
  | rfl => id_as_iso A


def Cat.Iso.of_split_mono{CC: Cat}{A B: CC.Ob}(f: A ⟶ B)(g: B ⟶ A):
  g ≪ f = 𝟙 → epi f → CC.Iso A B
:= by
  intro H1 H2
  refine ⟨f, g, H1, H2 ?_⟩
  rw [←Cat.assoc, H1]
  simp only [Cat.right_id, Cat.left_id]

def Cat.Iso.of_split_epi{CC: Cat}{A B: CC.Ob}(f: A ⟶ B)(g: B ⟶ A):
  f ≪ g = 𝟙 → mono f → CC.Iso A B
:= by
  intro H1 H2
  refine ⟨f, g, H2 ?_, H1⟩
  rw [Cat.assoc, H1]
  simp only [Cat.right_id, Cat.left_id]

theorem split_mono_epi_to_iso{CC: Cat}{A B: CC.Ob}(f: A ⟶ B):
  splitMono f → epi f → iso f
:=
  λ ⟨g, H1⟩ H2 => (Cat.Iso.of_split_mono f g H1 H2).is_iso

theorem split_epi_mono_to_iso{CC: Cat}{A B: CC.Ob}(f: A ⟶ B):
  splitEpi f → mono f → iso f
:=
  λ ⟨g, H1⟩ H2 => (Cat.Iso.of_split_epi f g H1 H2).is_iso

theorem id_is_iso{CC: Cat}(A: CC.Ob): iso (CC.id A) :=
  (id_as_iso A).is_iso


abbrev Cat.Iso.refl{CC: Cat} := @id_as_iso CC
abbrev Cat.Iso.symm{CC: Cat} := @Cat.Iso.inverse CC
abbrev Cat.Iso.trans{CC: Cat}{A B C} f g := @Cat.Iso.compose CC A B C g f

instance{CC: Cat}: Trans CC.Iso CC.Iso CC.Iso where
  trans := Cat.Iso.trans


def Cat.core(CC: Cat): Cat := {
  Ob := CC.Ob,
  Hom := CC.Iso,
  id := id_as_iso,
  compose g := g.compose,
  left_id f := by
    ext
    simp only [Cat.Iso.compose, id_as_iso, Cat.left_id]
  right_id f := by
    ext
    simp only [Cat.Iso.compose, id_as_iso, Cat.right_id]
  assoc h g f:= by
    ext
    simp only [Cat.Iso.compose, Cat.assoc]
}

namespace Cat.core
  @[ext]
  theorem hom_ext{CC: Cat}{A B: CC.core.Ob}{i₁ i₂: A ⟶ B}:
    i₁.f = i₂.f → i₁ = i₂
  := Cat.Iso.ext

  @[simp]
  theorem compose_f{CC: Cat}{A B C: CC.core.Ob}(g: B ⟶ C)(f: A ⟶ B):
    (g ≪ f).f = g.f ≪ f.f
  := rfl

  @[simp]
  theorem id_f{CC: Cat}(A: CC.core.Ob):
    (CC.core.id A).f = 𝟙
  := rfl
end Cat.core
