import OMAStatements.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link

open OMA.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link
open Set Function
open scoped unitInterval
namespace OMA.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R2

/- 两个同胚共用一条由五段交换构成的闭辫。每五位编码一个标签的次序，
   实部在相邻位置间线性插值，虚部在交换过程中区分各股。 -/
def H1 : Prop :=
  let r (p : ℕ) (i : Fin 19) : ℝ := ↑((p / 32^i.val % 32) * 19 + i.val)
  let move (p q s : ℕ) (t : ℝ) (i : Fin 19) : ℂ :=
    ⟨(1-t)*r p i + t*r q i,t*(1-t)*r s i⟩
  let cat (f g : ℝ → Fin 19 → ℂ) (t : ℝ) :=
    if t ≤ 1/2 then f (2*t) else g (2*t-1)
  let u : ℕ := 22960502872239977127785629728
  let v : ℕ := 41221728675475721952936498
  let w : ℕ := 11702792724147205644657068165
  let x : ℕ := 7872658543008034669337053453
  let loop := cat (move u v u) (cat (move v u v) (cat (move u w v)
    (cat (move w x 11298931876768247205081498061) (cat (move x u 15129066057907418180401512773)
      (fun _ i => (r u i : ℂ))))))
  let braid : Set (Circle × ℂ) :=
    {z | ∃ t : I, ∃ i : Fin 19, z = (Circle.exp (2 * Real.pi * t.val),loop t.val i)}
  Nonempty (↥IdealChessboard ≃ₜ ↥(braidᶜ))

def H2 : Prop :=
  let r (p : ℕ) (i : Fin 19) : ℝ := ↑((p / 32^i.val % 32) * 19 + i.val)
  let move (p q s : ℕ) (t : ℝ) (i : Fin 19) : ℂ :=
    ⟨(1-t)*r p i + t*r q i,t*(1-t)*r s i⟩
  let cat (f g : ℝ → Fin 19 → ℂ) (t : ℝ) :=
    if t ≤ 1/2 then f (2*t) else g (2*t-1)
  let u : ℕ := 22960502872239977127785629728
  let v : ℕ := 41221728675475721952936498
  let w : ℕ := 11702792724147205644657068165
  let x : ℕ := 7872658543008034669337053453
  let loop := cat (move u v u) (cat (move v u v) (cat (move u w v)
    (cat (move w x 11298931876768247205081498061) (cat (move x u 15129066057907418180401512773)
      (fun _ i => (r u i : ℂ))))))
  let braid : Set (Circle × ℂ) :=
    {z | ∃ t : I, ∃ i : Fin 19, z = (Circle.exp (2 * Real.pi * t.val),loop t.val i)}
  Nonempty (↥(braidᶜ) ≃ₜ {z : ↥ThreeSphere // z ∉ chessboardLink})

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link.main := by
  rintro ⟨first⟩ ⟨second⟩
  exact ⟨first.trans second⟩

end OMA.R_opg_the_4x5_chessboard_complex_is_the_complement_of_a_link_which_link_R2
