import Primus.Core.Category


abbrev op(CC: Cat): Cat := {
  Ob := CC.Ob,
  Hom A B := B ⟶ A,
  id := CC.id,
  compose g f := f ≪ g,
  left_id := CC.right_id
  right_id := CC.left_id
  assoc h g f := Eq.symm (CC.assoc f g h)
}
