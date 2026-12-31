import OMAReductions.R_mo_491716_R1_H1_R2

-- Step mo-491716.R1.H1.R2.H1: hypothesis H1 of reduction mo-491716.R1.H1.R2
-- Credit: @survexman

/-!
A normalized ratio (poles S with s elements, a numerator of degree p-j off S, j-s extra pole
multiplicities) is sent to the quotient of the two products of the factors X-x in the field
F_p[X]/(X^p-X-1). Each factor is a u-th root of unity there, so the image is one of at most u
roots. Two ratios with the same image give monic products of degree p that are congruent modulo
X^p-X-1, hence equal; comparing roots recovers the ratio.
-/

namespace OMA.P_mo_491716_R1_H1_R2_H1

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- Normalized ratios: `s` distinct poles `S`, a numerator of degree `p-j` off the poles
and `j-s` extra pole multiplicities. -/
abbrev Dom (p j : ℕ) [Fact p.Prime] :=
  Σ s : Fin (j + 1), Σ S : {S : Finset (ZMod p) // S.card = s},
    Sym {x // x ∉ S.1} (p - j) × Sym S.1 (j - s)

def num {j : ℕ} (d : Dom p j) : Multiset (ZMod p) := d.2.2.1.1.map Subtype.val

def den {j : ℕ} (d : Dom p j) : Multiset (ZMod p) := d.2.1.1.1 + d.2.2.2.1.map Subtype.val

lemma mem_den {j : ℕ} (d : Dom p j) (x : ZMod p) : x ∈ den d ↔ x ∈ d.2.1.1 := by
  simpa [den] using fun h _ => h

lemma card_nd {j : ℕ} (d e : Dom p j) (hj : j ≤ p) : (num d + den e).card = p := by
  have := e.1.isLt
  simp [num, den, e.2.1.2]
  omega

lemma card_Dom (j : ℕ) : Fintype.card (Dom p j) = ∑ s : Fin (j+1), p.choose s *
    ((p - s).multichoose (p - j) * (s : ℕ).multichoose (j - s)) := by
  rw [Fintype.card_sigma]
  congr! with s
  have (S : {S : Finset (ZMod p) // S.card = s}) := S.2
  simp [Sym.card_sym_eq_multichoose, this]

lemma comb {N1 N2 D1 D2 : Multiset (ZMod p)} (h1 : ∀ x ∈ N1, x ∉ D1) (h2 : ∀ x ∈ N2, x ∉ D2)
    (h : N1 + D2 = N2 + D1) : N1 = N2 ∧ D1 = D2 := by
  simp only [Multiset.ext, ← forall_and]
  intro x
  have c (N D : Multiset (ZMod p)) (h : ∀ x ∈ N, x ∉ D) : N.count x = 0 ∨ D.count x = 0 := by
    simpa only [Multiset.count_eq_zero, imp_iff_not_or] using h x
  have := congrArg (Multiset.count x) h
  simp only [Multiset.count_add] at this
  have := c N1 D1 h1
  have := c N2 D2 h2
  omega

lemma sep {M N : Multiset (ZMod p)} (hM : M.card = p) (hN : N.card = p)
    (h : (X^p-X-1 : (ZMod p)[X]) ∣ (M.map fun x => X - C x).prod - (N.map fun x => X - C x).prod) :
    M = N := by
  have mon (M : Multiset (ZMod p)) (hM : M.card = p) : IsMonicOfDegree (M.map fun x => X - C x).prod p :=
    ⟨by rw [natDegree_multiset_prod_X_sub_C_eq_card, hM], monic_multisetProd_X_sub_C _⟩
  by_contra hne
  have up := (mon M hM).natDegree_sub_lt (NeZero.ne p) (mon N hN)
  have lo := natDegree_le_of_dvd h (sub_ne_zero.mpr fun e => hne (by simpa using congrArg roots e))
  rw [OMA.BellProjective.trinomial_degree (Fact.out : p.Prime).one_lt] at lo
  omega

end OMA.P_mo_491716_R1_H1_R2_H1

open Polynomial OMA.P_mo_491716_R1_H1_R2_H1 in
theorem OMA.solution : OMA.R_mo_491716_R1_H1_R2.H1 := by
  intro p u hp hu hdiv j hj
  have : Fact p.Prime := ⟨hp⟩
  let f : (ZMod p)[X] := X^p-X-1
  have : Fact (Irreducible f) := ⟨OMA.BellProjective.artin_irreducible p⟩
  have root (x : ZMod p) : AdjoinRoot.mk f (X - C x) ^ u = 1 := by
    rw [← map_pow, ← map_one (AdjoinRoot.mk f), AdjoinRoot.mk_eq_mk]
    have h := map_dvd (aeval (X - C x : (ZMod p)[X])) hdiv
    simp only [map_sub, map_pow, aeval_X, map_one] at h
    simpa [sub_pow_char, ← C_pow, ZMod.pow_card] using h
  let G (M : Multiset (ZMod p)) := AdjoinRoot.mk f (M.map fun x => X - C x).prod
  have pw M : G M ^ u = 1 := by simp [G, map_multiset_prod, ← Multiset.prod_map_pow, root, -map_sub]
  have ne M : G M ≠ 0 := fun h => by simpa [h, hu.ne'] using pw M
  rw [← card_Dom]
  refine (Finset.card_le_card_of_injOn (s := .univ) (t := (nthRoots u 1).toFinset)
    (fun d : Dom p j => G (num d) / G (den d)) (fun d _ => by simp [mem_nthRoots hu, div_pow, pw])
    fun d1 _ d2 _ h => ?_).trans ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
  rw [div_eq_div_iff (ne _) (ne _)] at h
  simp only [G, ← map_mul, ← Multiset.prod_add, ← Multiset.map_add, AdjoinRoot.mk_eq_mk] at h
  have disj (d : Dom p j) (x) (hx : x ∈ num d) : x ∉ den d := by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.mp hx
    exact mt (mem_den d _).mp y.2
  obtain ⟨hN, hD⟩ := comb (disj d1) (disj d2) (sep (card_nd _ _ hj) (card_nd _ _ hj) h)
  obtain ⟨s1, ⟨S1, hS1⟩, A1, B1⟩ := d1
  obtain ⟨s2, ⟨S2, hS2⟩, A2, B2⟩ := d2
  obtain rfl : S1 = S2 := by
    ext x
    simpa [mem_den] using iff_of_eq (congrArg (x ∈ ·) hD)
  obtain rfl : s1 = s2 := Fin.ext (hS1.symm.trans hS2)
  obtain rfl : A1 = A2 := Subtype.ext (Multiset.map_injective Subtype.val_injective hN)
  obtain rfl : B1 = B2 := Subtype.ext (Multiset.map_injective Subtype.val_injective (add_left_cancel hD))
  rfl
