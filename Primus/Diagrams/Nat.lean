import Primus.Core.Category
import Primus.Diagrams.EqualizerDiagram
import Primus.Diagrams.PullbackDiagram
import Primus.Diagrams.PushoutDiagram


def natCat: Cat.{1, 0} := {
  Ob := Nat
  Hom := Nat.le
  id _ := Nat.le.refl
  compose g f := Nat.le_trans f g
  left_id _ := rfl
  right_id _:= rfl
  assoc _ _ _ := rfl
}

def natCat.initial: natCat.InitialOb :=
  {
    I := Nat.zero
    isInitial := {
      u := Nat.zero_le
      unique _ := rfl
    }
  }

theorem natCat.is_mono{A B: natCat.Ob}(f: A ⟶ B): IsMono f :=
  λ _ => rfl

def natCat.equalizer{A B: natCat.Ob}(f₁ f₂: A ⟶ B): Equalizer f₁ f₂ :=
  Equalizer.mk f₁ f₂ A (𝟙 A)
    rfl
    (λ m _ => ⟨m, rfl⟩)
    (natCat.is_mono (𝟙 A))

def natCat.pullback{A₁ A₂ B: natCat.Ob}
  (f₁: A₁ ⟶ B)(f₂: A₂ ⟶ B): Pullback f₁ f₂
:= Lim.mk (pullbackFunctor f₁ f₂) (Nat.min A₁ A₂) (
    match · with
        | PullbackOb.A₁ => Nat.min_le_left A₁ A₂
        | PullbackOb.A₂ => Nat.min_le_right A₁ A₂
        | PullbackOb.B  => Nat.le_trans (Nat.min_le_left A₁ A₂) f₁
  ) (
    λ _ => rfl
  ) (
    λ _ π' _ => ⟨
      Nat.le_min.2 (And.intro (π' PullbackOb.A₁) (π' PullbackOb.A₂)),
      λ _ => ⟨λ _ => rfl, λ _ _ => rfl⟩
    ⟩
  )

def natCat.pushout{A B₁ B₂: natCat.Ob}
  (f₁: A ⟶ B₁)(f₂: A ⟶ B₂): Pushout f₁ f₂
:= CoLim.mk (pushoutFunctor f₁ f₂) (Nat.max B₁ B₂) (
    match · with
        | PushoutOb.A  => Nat.le_trans f₁ (Nat.le_max_left B₁ B₂)
        | PushoutOb.B₁ => Nat.le_max_left B₁ B₂
        | PushoutOb.B₂ => Nat.le_max_right B₁ B₂
  ) (
    λ _ => rfl
  ) (
    λ _ π' _ => ⟨
      Nat.max_le.2 (And.intro (π' PushoutOb.B₁) (π' PushoutOb.B₂)),
      λ _ => ⟨λ _ => rfl, λ _ _ => rfl⟩
    ⟩
  )
