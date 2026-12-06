import Primus.Core.Category
import Primus.Limits.CoCone

variable {JJ CC: Cat}(F: Fun JJ CC)

abbrev IsCoLim(L: (coConeCat F).Ob) := IsInitial L
abbrev CoLim := (coConeCat F).InitialOb

def CoLim.mk
  N π (H1: IsCoCone F (N:=N) π)
  (u:  ∀{N'} π',    IsCoCone F (N:=N') π'  → (N ⟶ N'))
  (H2: ∀{N'} π' (H: IsCoCone F (N:=N') π') h, (∀ J, h ≪ π J = π' J) ↔ h = u π' H):
  CoLim F
:= {
  I         := ⟨N, π, H1⟩
  isInitial := {
    u X         := ⟨u X.π X.comm, (H2 X.π X.comm _).2 rfl⟩
    unique{X} g := CoConeHom.ext ((H2 X.π X.comm g.h).1 g.fac)
  }
}

variable {F: Fun JJ CC}(L: CoLim F)

@[ext]
theorem CoLim.hom_ext{X}{h₁ h₂: L.I.N ⟶ X}:
  (∀ J, h₁ ≪ L.I.π J = h₂ ≪ L.I.π J) → h₁ = h₂
:= by
  let FF := coConeCat F
  intro H
  let A : FF.Ob    := ⟨X, (h₁ ≪ L.I.π ·), λ f => by rw [←CC.assoc, L.I.comm f]⟩
  let f₁: L.I ⟶ A := ⟨h₁, λ _ => rfl⟩
  let f₂: L.I ⟶ A := ⟨h₂, λ J => (H J).symm⟩

  exact congrArg CoConeHom.h (Cat.InitialOb.hom_ext L f₁ f₂)

variable {N'}(π': ∀ J, F J ⟶ N')(H: IsCoCone F π')

def CoLim.lift: L.I.N ⟶ N' :=
  (L.u (CoConeOb.mk N' π' H)).h

@[simp]
theorem CoLim.fac: ∀ J, L.lift π' H ≪ L.I.π J = π' J :=
  (L.u (CoConeOb.mk N' π' H)).fac

theorem CoLim.lift_unique{h: L.I.N ⟶ N'}:
  (∀ J, h ≪ L.I.π J = π' J) ↔ h = L.lift π' H
:= by
  constructor
  · intro H2
    apply L.hom_ext
    intro J
    rw [H2 J, L.fac]
  · exact λ H2 J => H2 ▸ L.fac π' H J
