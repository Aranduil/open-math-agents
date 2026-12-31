import OMAStatements.S_oeis_a002618_c2
import Mathlib

namespace OMA.OEISA002618C2

open OMA.S_oeis_a002618_c2

open OMA.S_oeis_a002618_c2

theorem isAP_iff {n : ℕ} (f : Fin n → Fin n) :
    IsAPPermutation f ↔ ∃ c d : ℕ, ∀ i : Fin n, (f i).val = (c + d * i.val) % n := by
  unfold IsAPPermutation
  constructor
  · rintro ⟨c, d, h⟩
    exact ⟨c, d, fun i => by rw [h i]⟩
  · rintro ⟨c, d, h⟩
    exact ⟨c, d, fun i => Fin.ext (h i)⟩

theorem gcd_witness (n d : ℕ) (hn : 0 < n) (hg : ¬ Nat.Coprime n d) :
    ∃ k e : ℕ, 0 < k ∧ k < n ∧ d * k = e * n := by
  have hg0 : 0 < Nat.gcd n d := Nat.gcd_pos_of_pos_left d hn
  have hg2 : 2 ≤ Nat.gcd n d := by
    have h1 : Nat.gcd n d ≠ 1 := hg
    omega
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left n d
  obtain ⟨e, he⟩ := Nat.gcd_dvd_right n d
  generalize Nat.gcd n d = g at hg2 hk he
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, Nat.mul_zero] at hk
      omega
    · exact h0
  refine ⟨k, e, hk0, ?_, ?_⟩
  · have h2 : 2 * k ≤ g * k := Nat.mul_le_mul_right k hg2
    omega
  · rw [he, hk]
    ring

theorem coprime_of_inj {n : ℕ} (hn : 0 < n) (f : Fin n → Fin n) (hf : Function.Injective f)
    (c d : ℕ) (h : ∀ i : Fin n, (f i).val = (c + d * i.val) % n) : Nat.Coprime n d := by
  by_contra hg
  obtain ⟨k, e, hk0, hkn, hke⟩ := gcd_witness n d hn hg
  have h1 := h ⟨k, hkn⟩
  have h0 := h ⟨0, hn⟩
  have hfeq : f ⟨k, hkn⟩ = f ⟨0, hn⟩ := by
    apply Fin.ext
    rw [h1, h0]
    show (c + d * k) % n = (c + d * 0) % n
    rw [hke, Nat.mul_zero, Nat.add_zero, Nat.add_mul_mod_self_right]
  have hk : k = 0 := congrArg Fin.val (hf hfeq)
  omega

theorem inj_of_coprime {n : ℕ} (c d : ℕ) (hd : Nat.Coprime n d) (i j : ℕ) (hi : i < n)
    (hj : j < n) (h : (c + d * i) % n = (c + d * j) % n) : i = j := by
  have h2 : d * i ≡ d * j [MOD n] := Nat.ModEq.add_left_cancel' c h
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.cancel_left_of_coprime hd h2) hi hj

def gmap (n : ℕ) (hn : 0 < n) (p : ℕ × ℕ) : Fin n → Fin n :=
  fun i => ⟨(p.1 + p.2 * i.val) % n, Nat.mod_lt _ hn⟩

def Tset (n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range n ×ˢ (Finset.range n).filter (fun d => n.Coprime d)

theorem mem_Tset {n c d : ℕ} : (c, d) ∈ Tset n ↔ c < n ∧ d < n ∧ n.Coprime d := by
  simp only [Tset, Finset.mem_product, Finset.mem_range, Finset.mem_filter]

theorem card_Tset (n : ℕ) : (Tset n).card = n * Nat.totient n := by
  unfold Tset
  rw [Finset.card_product, Finset.card_range, Nat.totient_eq_card_coprime]

theorem gmap_injOn (n : ℕ) (hn : 0 < n) : Set.InjOn (gmap n hn) ↑(Tset n) := by
  rintro ⟨c, d⟩ hcd ⟨c', d'⟩ hcd' hgg
  rw [Finset.mem_coe] at hcd hcd'
  obtain ⟨hc, hd, -⟩ := mem_Tset.1 hcd
  obtain ⟨hc', hd', -⟩ := mem_Tset.1 hcd'
  have e0 : (c + d * 0) % n = (c' + d' * 0) % n := congrArg Fin.val (congrFun hgg ⟨0, hn⟩)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at e0
  have hdd : d = d' := by
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · have e1 : (c + d * 1) % n = (c' + d' * 1) % n :=
        congrArg Fin.val (congrFun hgg ⟨1, h1⟩)
      rw [← e0, Nat.mul_one, Nat.mul_one] at e1
      exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' c e1) hd hd'
    · omega
  rw [e0, hdd]

theorem main' : 
    ∀ n : ℕ, 0 < n →
    Nat.card { f : Fin n → Fin n | Function.Bijective f ∧ IsAPPermutation f } = a n
    := by
  intro n hn
  have hset : { f : Fin n → Fin n | Function.Bijective f ∧ IsAPPermutation f }
      = ↑((Tset n).image (gmap n hn)) := by
    ext f
    rw [Finset.coe_image, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb, hap⟩
      obtain ⟨c, d, h⟩ := (isAP_iff f).1 hap
      have h' : ∀ i : Fin n, (f i).val = (c % n + d % n * i.val) % n := by
        intro i
        rw [h i]
        exact (Nat.ModEq.add (Nat.mod_modEq c n)
          (Nat.ModEq.mul_right i.val (Nat.mod_modEq d n))).symm
      refine ⟨(c % n, d % n), ?_, ?_⟩
      · rw [Finset.mem_coe]
        exact mem_Tset.2 ⟨Nat.mod_lt _ hn, Nat.mod_lt _ hn,
          coprime_of_inj hn f hb.injective _ _ h'⟩
      · funext i
        exact Fin.ext (h' i).symm
    · rintro ⟨⟨c, d⟩, hmem, rfl⟩
      rw [Finset.mem_coe] at hmem
      obtain ⟨-, -, hcop⟩ := mem_Tset.1 hmem
      refine ⟨Function.Injective.bijective_of_finite ?_, (isAP_iff _).2 ⟨c, d, fun i => rfl⟩⟩
      intro i j hij
      exact Fin.ext (inj_of_coprime c d hcop i.val j.val i.isLt j.isLt (congrArg Fin.val hij))
  unfold a
  rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset,
    Finset.card_image_of_injOn (gmap_injOn n hn), card_Tset]

end OMA.OEISA002618C2

theorem OMA.solution : type_of% @OMA.S_oeis_a002618_c2.main := by
  exact OMA.OEISA002618C2.main'
