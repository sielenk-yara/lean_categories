import Primus.Core.Category
import Primus.Core.Functor
import Primus.Diagrams.Discrete
import Primus.Diagrams.Two
import Primus.Diagrams.EqualizerDiagram
import Primus.Diagrams.PullbackDiagram


def sortCat.{m}: Cat.{m+1, m} := {
  Ob := Sort m,
  Hom A B :=  A -> B,
  id _ x := x,
  compose g f x := g (f x)
  left_id _ := rfl
  right_id _ := rfl
  assoc _ _ _ := rfl
}

def sortCat.initial: sortCat.InitialOb := {
  I         := PEmpty
  isInitial := {
    u _        := PEmpty.elim
    unique _ _ := funext (nomatch ·)
  }
}

def sortCat.terminal: sortCat.TerminalOb := {
  T := PUnit
  isTerminal := {
    u _ := λ _ => PUnit.unit
    unique _ g := funext (match g · with | _ => rfl)
  }
}

def sortCat.obToHom{A: sortCat.Ob}(x: A):
  sortCat.Hom sortCat.terminal A
:=
  λ _ => x

theorem sortCat.obToHom.injective(A: sortCat.Ob):
  Function.Injective (@obToHom A)
:=
  λ _ _ H1 => congrFun H1 PUnit.unit

theorem sortCat.obToHom.surjective(A: sortCat.Ob):
  Function.Surjective (@obToHom A)
:=
  λ f => ⟨f PUnit.unit, rfl⟩

theorem sortCat.mono_to_injective{A B: sortCat.Ob}(f: sortCat.Hom A B):
  IsMono f → Function.Injective f
:= by
  intro H1 x1 x2 H2
  rw [←@obToHom.injective A x1 x2]
  apply H1
  funext t
  assumption

theorem sortCat.injective_to_mono{A B: sortCat.Ob}(f: sortCat.Hom A B):
  Function.Injective f → IsMono f
:= by
  intro H1 X g1 g2 H2
  funext x
  apply H1
  show (f ≪ g1) x = _
  rw [H2]
  rfl

theorem sortCat.mono_iff_injective{A B: sortCat.Ob}(f: sortCat.Hom A B):
  IsMono f ↔ Function.Injective f
:=
  ⟨mono_to_injective f, injective_to_mono f⟩

theorem sortCat.epi_to_surjective{A B: sortCat.{m+1}.Ob}(f: sortCat.Hom A B):
  IsEpi f → Function.Surjective f
:= by
  intro Hepi b
  let g1: sortCat.Hom B _ := λ b' => ULift.up True
  let g2: sortCat.Hom B _ := λ b' => ULift.up (∃a, f a = b')
  show (g2 b).down
  rw [←@Hepi _ g1 g2 ?_]
  exact True.intro
  funext a'
  simp [sortCat, g1, g2]
  exact ⟨a', rfl⟩

theorem sortCat.surjective_to_epi{A B: sortCat.{m+1}.Ob}(f: sortCat.Hom A B):
  Function.Surjective f → IsEpi f
:= by
  intro Hsurj C g1 g2 Heq1
  funext b
  have ⟨a, Heq2⟩ := Hsurj b
  rw [←Heq2]
  show (g1 ≪ f) a = (g2 ≪ f) a
  rw [Heq1]

theorem sortCat.epi_iff_surjective{A B: sortCat.{m+1}.Ob}(f: sortCat.Hom A B):
  IsEpi f ↔ Function.Surjective f
:=
  ⟨epi_to_surjective f, surjective_to_epi f⟩


theorem sortCat.split_epi_to_surjective{A B: sortCat.Ob}(f: sortCat.Hom A B):
  IsSplitEpi f → Function.Surjective f
:= by
  intro ⟨g, H1⟩ b
  refine  ⟨g b, ?_⟩
  show (f ≪ g) b = b
  exact (congrFun H1 b)

theorem sortCat.surjective_to_split_epi{A B: sortCat.Ob}(f: sortCat.Hom A B):
  Function.Surjective f → IsSplitEpi f
:= by
  intro H1
  refine ⟨λ b => Classical.choose (H1 b), ?_⟩
  funext b
  exact Classical.choose_spec (H1 b)

theorem sortCat.split_epi_iff_surjective{A B: sortCat.Ob}(f: sortCat.Hom A B):
  IsSplitEpi f ↔ Function.Surjective f
:=
  ⟨split_epi_to_surjective f, surjective_to_split_epi f⟩

theorem sortCat.epi_to_split_epi.{m}{A B: sortCat.{m+1}.Ob}(f: sortCat.Hom A B):
  IsEpi f → IsSplitEpi f
:= by
  intro H
  apply surjective_to_split_epi f
  apply epi_to_surjective f H


def sortCat.equalizer{A B: sortCat.Ob}(f₁ f₂: sortCat.Hom A B):
  Equalizer f₁ f₂
:= by
  refine Equalizer.mk f₁ f₂ { a // f₁ a = f₂ a } Subtype.val
    (funext Subtype.property) ?H2 ?H3
  case H2 =>
    intro O m Hm
    refine ⟨λ o => ⟨m o, ?_⟩ , ?_⟩
    . show (f₁ ≪ m) o = _
      rw [Hm]
      rfl
    . funext o
      rfl
  case H3 =>
    intro A' g₁ g₂ Hg
    funext a
    apply Subtype.ext
    show (Subtype.val ≪ g₁) a = (Subtype.val ≪ g₂) a
    rw [Hg]

def sortCat.coequalizer{A B: sortCat.Ob}(f₁ f₂: sortCat.Hom A B):
  CoEqualizer f₁ f₂
:= by
  refine CoEqualizer.mk f₁ f₂
    (Quot (λ b₁ b₂ => ∃a, f₁ a = b₁ ∧ f₂ a = b₂))
    (Quot.mk _)
    ?H1 ?H2 ?H3
  case H1 =>
    funext a
    exact Quot.sound ⟨a, rfl, rfl⟩
  case H2 =>
    intro O m Hm
    refine ⟨Quot.lift m ?_, rfl⟩
    intro b₁ b₂ ⟨a, Ha₁, Ha₂⟩
    exact Ha₁ ▸ Ha₂ ▸ congrFun Hm a
  case H3 =>
    intro O g₁ g₂ Hg
    exact funext (Quot.ind (congrFun Hg))


def sortCat.pullback.{u}{X₁ X₂ Y: sortCat.{u+1}.Ob}
  (f₁: sortCat.Hom X₁ Y)(f₂: sortCat.Hom X₂ Y): Pullback f₁ f₂ :=
by
  refine {
    T := {
      N := { xx: X₁ × X₂ // f₁ xx.1 = f₂ xx.2 }
      π J X := match J with
        | PullbackOb.A₁ => X.val.1
        | PullbackOb.A₂ => X.val.2
        | PullbackOb.B => f₁ X.val.1
      comm f := match f with
        | PullbackHom.idA₁ => sortCat.left_id _
        | PullbackHom.idA₂ => sortCat.left_id _
        | PullbackHom.idB => sortCat.left_id _
        | PullbackHom.f₁ => rfl
        | PullbackHom.f₂ => funext (Eq.symm ·.property)
    }
    isTerminal := {
      u X := {
        h x := ⟨
          ⟨X.π PullbackOb.A₁ x, X.π PullbackOb.A₂ x⟩,
          Eq.trans
            (congrArg (· x) (X.comm PullbackHom.f₁))
            (Eq.symm
              (congrArg (· x) (X.comm PullbackHom.f₂))
            )
        ⟩
        fac J := match J with
          | PullbackOb.A₁ => rfl
          | PullbackOb.A₂ => rfl
          | PullbackOb.B => X.comm PullbackHom.f₁
      }
      unique X g := ?unique
    }
  }
  · case unique =>
    apply ConeHom.ext
    funext x
    apply Subtype.ext
    apply Prod.ext
    · apply congrArg (· x) (g.fac PullbackOb.A₁)
    · apply congrArg (· x) (g.fac PullbackOb.A₂)

def sortCat.lim{JJ: Cat}(F: Fun JJ sortCat): Lim F :=
  {
    T := {
      N := { X // ∀{J₁ J₂} f, F.onHom f (X J₁) = X J₂ }
      π J := by
        intro ⟨X, _⟩
        exact X J
      comm {J₁ J₂} f := by
        funext X
        exact X.property f
    }
    isTerminal := {
      u X := {
        h x := ⟨
          (X.π · x),
          by
            intro J₁ J₂ f
            simp
            rw [←X.comm f]
            rfl
        ⟩
        fac J := rfl
      }
      unique X := by
        intro ⟨h', fac'⟩
        congr
        funext x
        ext J
        simp [←fac' J, sortCat]
    }
  }
