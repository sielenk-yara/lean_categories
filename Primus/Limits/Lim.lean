import Primus.Core.Category
import Primus.Limits.Cone

variable {JJ CC: Cat}(F: Fun JJ CC)

abbrev IsLim(L: (coneCat F).Ob) := IsTerminal L
abbrev Lim := (coneCat F).TerminalOb

def Lim.mk N π (H1: IsCone F (N:=N) π):
  (∀ N' π', IsCone F (N:=N') π' → { u // ∀ h, (∀ J, π J ≪ h = π' J) ↔ h = u}) → Lim F
:= by
  intros H2
  let H3 (X: (coneCat F).Ob) := H2 X.N X.π X.comm

  refine {
    T          := ⟨N, π, H1⟩
    isTerminal := {
      u X         := ⟨(H3 X).val, ((H3 X).property _).mpr rfl⟩
      unique{X} g := ConeHom.ext (((H3 X).property g.h).mp g.fac)
    }
  }

variable {F: Fun JJ CC}(L: Lim F)

@[ext]
theorem Lim.hom_ext{X}{h₁ h₂: X ⟶ L.T.N}:
  (∀ J, L.T.π J ≪ h₁ = L.T.π J ≪ h₂) → h₁ = h₂
:= by
  let FF := coneCat F
  intro H
  let A : FF.Ob        := ⟨X, (L.T.π · ≪ h₁), λ f => by rw [CC.assoc, L.T.comm f]⟩
  let f₁: A ⟶ L.T := ⟨h₁, λ _ => rfl⟩
  let f₂: A ⟶ L.T := ⟨h₂, λ J => (H J).symm⟩

  exact congrArg ConeHom.h (Cat.TerminalOb.hom_ext L f₁ f₂)

variable{N'}(π': ∀ J, N' ⟶ F J)(H: IsCone F π')

def Lim.lift: N' ⟶ L.T.N :=
  (L.u (ConeOb.mk N' π' H)).h

@[simp]
theorem Lim.fac: ∀ J, L.T.π J ≪ L.lift π' H = π' J :=
  (L.u (ConeOb.mk N' π' H)).fac

theorem Lim.lift_unique{h: N' ⟶ L.T.N}:
  (∀ J, L.T.π J ≪ h = π' J) ↔ h = L.lift π' H
:= by
  constructor
  · intro H2
    apply L.hom_ext
    intro J
    rw [H2 J, L.fac]
  · exact λ H2 J => H2 ▸ L.fac π' H J
