import OMAStatements.S_mo_484035
import Mathlib
open Finset

open OMA.S_mo_484035

namespace Proof_mo_484035

end Proof_mo_484035

open Proof_mo_484035 in
theorem OMA.solution : type_of% @OMA.S_mo_484035.main := by
  have ins {s : Finset ℕ} {x : ℕ} (h : x ∉ s) :
      stats (insert x s) = takeStep x (stats s) := by simp [stats,takeStep,h,Nat.add_comm]
  have next (n : ℕ) : ground (n+1) = insert (n+1) (ground n) := by
    ext x
    simp [ground]
    omega
  have inv (n : ℕ) :
      (∀ t ∈ table n, recover n t ⊆ ground n ∧ stats (recover n t) = t) ∧
      (∀ s ⊆ ground n, stats s ∈ table n) := by
    induction n with
    | zero => simp [table,recover,ground,stats]
    | succ n ih =>
      constructor
      · intro t ht
        by_cases hold : t ∈ table n
        · obtain ⟨hs,he⟩ := ih.1 t hold
          exact ⟨by simpa [recover,hold,next] using hs.trans (subset_insert (n+1) (ground n)), by simpa [recover,hold] using he⟩
        · obtain ⟨u,hu,rfl⟩ := mem_image.mp ((mem_union.mp ht).resolve_left hold)
          obtain ⟨hs,he⟩ := ih.1 u hu
          rw [recover,if_neg hold,show minus (takeStep (n+1) u) (1,n+1,(n+1)^2) = u by simp [minus,takeStep],next,ins (fun h => by have := (mem_Icc.mp (hs h)).2; omega),he]
          exact ⟨insert_subset_insert _ hs,rfl⟩
      · intro s hs
        rw [next] at hs
        by_cases h : n+1 ∈ s
        · refine mem_union_right _ (mem_image.mpr ⟨_,ih.2 (s.erase (n+1)) fun x hx => (mem_insert.mp (hs (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1,?_⟩)
          rw [← ins (notMem_erase _ _), insert_erase h]
        · apply mem_union_left
          apply ih.2
          intro x hx
          exact (mem_insert.mp (hs hx)).resolve_left (fun e => h (e ▸ hx))
  intro n hn
  have cardG : (ground n).card = n := by simp [ground]
  have comp (s : Finset ℕ) (hs : s ⊆ ground n) :
      stats (ground n \ s) = minus (stats (ground n)) (stats s) := by
    have hsum (f : ℕ → ℕ) : (∑ i ∈ ground n \ s, f i) = (∑ i ∈ ground n, f i) - ∑ i ∈ s, f i := by
      have h := sum_sdiff (f := f) hs
      omega
    simp [stats,minus,card_sdiff_of_subset hs,hsum]
  have non : (feasible n).Nonempty :=
    ⟨stats {1},mem_filter.mpr ⟨(inv n).2 _ (by simp [ground]; omega),by simp [stats]; omega⟩⟩
  obtain ⟨t,ht,hmax⟩ := exists_max_image (feasible n) (value n) non
  constructor
  · exact ⟨_,mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,hmax⟩,rfl⟩⟩
  · intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨huf,hbest⟩ := mem_filter.mp hu
    obtain ⟨hut,hu0,hun⟩ := mem_filter.mp huf
    obtain ⟨hs,he⟩ := (inv n).1 u hut
    have hc : (recover n u).card = u.1 := congrArg Prod.fst he
    refine ⟨hs,card_pos.mp (hc ▸ hu0),card_pos.mp ?_,?_⟩
    · rw [card_sdiff_of_subset hs,cardG,hc]; omega
    · intro a ha ha₁ ha₂
      have hcard := card_pos.mpr ha₂
      rw [card_sdiff_of_subset ha,cardG] at hcard
      rw [comp _ ha,comp _ hs,he]
      exact hbest (stats a) (mem_filter.mpr ⟨(inv n).2 _ ha,card_pos.mpr ha₁,show a.card < n by omega⟩)
