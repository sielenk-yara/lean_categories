import Primus.Core.Category
import Primus.Limits.CoCone


abbrev CoLim{JJ CC: Cat}(F: Fun JJ CC) :=
  InitialObject (coConeCat F)

def CoLim.mk{JJ CC: Cat}(F: Fun JJ CC)
  N π (H1: IsCoCone F (N:=N) π)
  (u:  ∀{N'} π',    IsCoCone F (N:=N') π'  -> CC.Hom N N')
  (H2: ∀{N'} π' (H: IsCoCone F (N:=N') π') h, (∀ J, h ≪ π J = π' J) ↔ h = u π' H):
  CoLim F
:= {
  I := ⟨N, π, H1⟩
  u X := ⟨u X.π X.comm, (H2 X.π X.comm _).2 rfl⟩
  unique X g := CoConeHom.ext ((H2 X.π X.comm g.h).1 g.fac)
}
