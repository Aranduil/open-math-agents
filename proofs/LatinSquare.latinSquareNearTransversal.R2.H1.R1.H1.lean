import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1
import Mathlib

/-!
Step `LatinSquare.latinSquareNearTransversal.R2.H1.R1.H1` (odd order). If `h (T i j) = f i * g j` for a
group `G` of odd order `n`, the cells `(i, g⁻¹ (f i))` carry the symbols `h⁻¹ ((f i)²)`. Squaring is
injective in a group of odd order (`powCoprime`), so these cells form a transversal; keeping the first
`n - 1` of them leaves a near-transversal.
-/

theorem OMA.solution : OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1.H1 := by
  rintro n T hn - ⟨G, _, f, g, h, hT⟩
  let c := Fin.castLEEmb (n.sub_le 1)
  let d i := (c i, g.symm (f (c i)))
  have inj {α} (F : Fin n × Fin n → α) (hF : (F ∘ d).Injective) :
      Function.Injective fun x : Finset.univ.image d => F x :=
    Set.InjOn.injective (by simpa using hF.injOn_range)
  refine ⟨_, ?_, inj Prod.fst c.injective, inj Prod.snd ((f.trans g.symm).injective.comp c.injective),
    inj (fun p => T.mat p.1 p.2) fun i j e => c.injective (f.injective
      ((powCoprime (n := 2) (by simpa [← Nat.card_congr f] using hn.coprime_two_right)).injective
        (by simpa [d, sq, hT] using congrArg h e)))⟩
  rw [Finset.card_image_of_injective (f := d) _ (.of_comp (f := Prod.fst) c.injective), Finset.card_fin]
