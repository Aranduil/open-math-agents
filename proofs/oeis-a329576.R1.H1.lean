import OMAReductions.R_oeis_a329576_R1
import Mathlib

-- Step oeis-a329576.R1.H1
-- Credit: @Aranduil

/-!
For the existence part we first construct an arbitrary valid infinite
sequence. Its rows have order U, B, A, V, W, Z with U and B even and
the other four odd. Each odd term in a row sees the two even terms
of its own row or the next. The only non-prime mixed sum in any window
is the one involving the A and the B slots.

Set U' = U + d and B = U + b. If r is U plus an odd term then r and
r+d must be prime. Cauchy-Schwarz supplies many such pairs in each
large interval for one common even d. The same counting argument
supplies many shifts b' that support three V,W,Z slots in the current
row and a dense family of prime pairs in the next. Two applications of
a CRT sieve ensure the simultaneous non-prime conditions on the A slots.

Finally choose each term minimally among prefixes admitting an infinite
continuation. No prime tuple conjecture is used.
-/

open Finset
namespace PrimeLayers

private def pairsAt (A : Finset ℕ) (d : ℕ) : Finset ℕ :=
  A.filter fun a => a + d ∈ A

private theorem pairsAt_total (A : Finset ℕ) (X : ℕ) :
    (∑ d ∈ range (X+1), (pairsAt A d).card) ≤ A.card ^ 2 := by
  rw [← card_sigma, sq, ← card_product]
  apply card_le_card_of_injOn (fun z : Σ _ : ℕ, ℕ => (z.2, z.2 + z.1))
  · rintro ⟨d,a⟩ h
    exact mem_product.mpr (mem_filter.mp (mem_sigma.mp h).2)
  · rintro ⟨d,a⟩ _ ⟨e,b⟩ _ h
    change (a,a+d) = (b,b+e) at h
    have hab := (Prod.mk.inj h).1
    have hde := (Prod.mk.inj h).2
    subst b
    have : d = e := Nat.add_left_cancel hde
    subst e
    rfl

private abbrev LayerCode := Bool × (Σ _ : ℕ, ℕ × ℕ)
private def layerEncode (u : (ℕ × ℕ) × ℕ × ℕ) : LayerCode :=
  if u.1.1 ≤ u.1.2 then (true, ⟨u.1.2-u.1.1,u.1.1,u.2.2⟩)
  else (false, ⟨u.1.1-u.1.2,u.1.2,u.2.1⟩)

private def layerDecode (v : LayerCode) : (ℕ × ℕ) × ℕ × ℕ :=
  let d := v.2.1
  let a := v.2.2.1
  let b := v.2.2.2
  if v.1 then ((a,a+d),b+d,b) else ((a+d,a),b,b+d)

private theorem pairsAt_energy (A B : Finset ℕ) (X : ℕ) (hA : ∀ a ∈ A, a ≤ X) :
    A.addEnergy B ≤ 2 * ∑ d ∈ range (X+1), (pairsAt A d).card * (pairsAt B d).card := by
  let E := ((A ×ˢ A) ×ˢ B ×ˢ B).filter fun u => u.1.1 + u.2.1 = u.1.2 + u.2.2
  let C := (univ : Finset Bool) ×ˢ ((range (X+1)).sigma fun d => pairsAt A d ×ˢ pairsAt B d)
  have left (u : (ℕ × ℕ) × ℕ × ℕ) (hu : u ∈ E) : layerDecode (layerEncode u) = u := by
    rcases u with ⟨⟨a,c⟩,b,e⟩
    simp only [E,mem_filter,mem_product] at hu
    by_cases h : a ≤ c <;> simp [layerDecode,layerEncode,h] <;> omega
  have hh : E.card ≤ C.card := by
    apply card_le_card_of_injOn layerEncode
    · rintro ⟨⟨a,c⟩,b,e⟩ hu
      simp only [E,mem_coe,mem_filter,mem_product] at hu
      obtain ⟨⟨⟨ha,hc⟩,hb,he⟩,eq⟩ := hu
      have ha' := hA _ ha
      have hc' := hA _ hc
      by_cases h : a ≤ c
      · have xa : a + (c-a) = c := by omega
        have xb : e + (c-a) = b := by omega
        simp [layerEncode,h,C,pairsAt,xa,xb,ha,hc,hb,he]
        omega
      · have xa : c + (a-c) = a := by omega
        have xb : b + (a-c) = e := by omega
        simp [layerEncode,h,C,pairsAt,xa,xb,ha,hc,hb,he]
        omega
    · intro u hu v hv h
      exact (left u hu).symm.trans ((congrArg layerDecode h).trans (left v hv))
  simpa only [C,E,addEnergy,card_product,card_sigma,card_univ,Fintype.card_bool] using hh

private theorem pairsAt_lower (A B : Finset ℕ) (X Y : ℕ)
    (hX : X ≤ Y) (hA : ∀ a ∈ A, a ≤ X) (hB : ∀ b ∈ B, b ≤ Y) (hY : 0 < Y) :
    (A.card * B.card)^2 ≤ 6 * Y * ∑ d ∈ range (X+1), (pairsAt A d).card * (pairsAt B d).card := by
  have h := card_sq_le_card_mul_addEnergy A B (range (3*Y))
  have hm : ∀ z ∈ A ×ˢ B, z.1 + z.2 ∈ range (3*Y) := by
    intro z hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have hax := hA _ ha
    have hby := hB _ hb
    rw [mem_range]
    omega
  rw [filter_eq_self.mpr hm, card_product, card_range] at h
  exact h.trans ((Nat.mul_le_mul_left _ (pairsAt_energy A B X hA)).trans_eq (by ring))

private theorem popular (A B : Finset ℕ) (X Y k r : ℕ)
    (hX : X ≤ Y) (hA : ∀ a ∈ A, a ≤ X) (hB : ∀ b ∈ B, b ≤ Y)
    (h0 : 0 < A.card) (h1 : 0 < B.card) (hY : 0 < Y)
    (h2 : 128 * (k+1) * Y ≤ A.card * B.card)
    (h3 : 128 * (r+1) * X * Y ≤ A.card^2 * B.card) :
    ∃ S : Finset ℕ, A.card * B.card ≤ 128 * Y * S.card ∧ ∀ d ∈ S, k < d ∧ d ≤ X ∧
      r < (A.filter fun a => a+d ∈ A).card ∧
      B.card^2 ≤ 128 * Y * (B.filter fun b => b+d ∈ B).card := by
  let D := range (X+1)
  let F := fun d => (pairsAt A d).card
  let G := fun d => (pairsAt B d).card
  let a := A.card
  let b := B.card
  let L := 128 * Y
  let S := D.filter fun d => k < d ∧ r < F d ∧ b^2 ≤ L * G d
  refine ⟨S, ?_, ?_⟩
  · have partial_sum :
        L * ∑ d ∈ D, F d * G d ≤
        (k+1) * (L * (a*b)) + X * (L * (r*b)) + a^2 * b^2 + S.card * (L * (a*b)) := by
      have estimate (d : ℕ) (hd : d ∈ D) :
          L * (F d * G d) ≤
          (if d ≤ k then L * (a*b) else 0) +
          (if 0 < d then L * (r*b) else 0) +
          F d * b^2 + (if d ∈ S then L * (a*b) else 0) := by
        have hf : F d ≤ a := card_filter_le _ _
        have hg : G d ≤ b := card_filter_le _ _
        have hfg := Nat.mul_le_mul_left L (Nat.mul_le_mul hf hg)
        by_cases dk : d ≤ k
        · rw [if_pos dk]
          omega
        have dk' := lt_of_not_ge dk
        by_cases df : F d ≤ r
        · rw [if_pos (show 0 < d by omega)]
          have hh := Nat.mul_le_mul_left L (Nat.mul_le_mul df hg)
          omega
        by_cases dg : b^2 ≤ L * G d
        · have mem : d ∈ S := mem_filter.mpr ⟨hd,dk',lt_of_not_ge df,dg⟩
          rw [if_pos mem]
          omega
        have hl : L * (F d * G d) ≤ F d * b^2 := by
          rw [mul_left_comm]
          exact Nat.mul_le_mul_left _ (le_of_not_ge dg)
        omega
      have small : (D.filter fun d => d ≤ k).card ≤ k+1 := by
        rw [← card_range (k+1)]
        exact card_le_card (fun d hd => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hd).2))
      have pos : (D.filter fun d => 0 < d).card ≤ X := by
        have hh : (D.filter fun d => 0 < d) ⊆ Icc 1 X := by
          intro d hd
          exact mem_Icc.mpr ⟨(mem_filter.mp hd).2,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hd).1)⟩
        simpa using card_le_card hh
      have sub : S ⊆ D := filter_subset _ _
      have good : D.filter (· ∈ S) = S := by
        ext d
        simp only [mem_filter,and_iff_right_iff_imp]
        exact fun hd => sub hd
      have sumF : (∑ d ∈ D, F d) ≤ a^2 := pairsAt_total A X
      have e := sum_le_sum estimate
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul,
        ← sum_filter, ← sum_filter, ← sum_filter, good,
        sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e
      exact e.trans (Nat.add_le_add_right
        (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ small)
          (Nat.mul_le_mul_right _ pos)) (Nat.mul_le_mul_right _ sumF)) _)
    have hlow : (a*b)^2 ≤ 6 * Y * ∑ d ∈ D, F d * G d := pairsAt_lower A B X Y hX hA hB hY
    have hsmall : (k+1) * (L * (a*b)) ≤ (a*b)^2 := by
      change 128 * (k+1) * Y ≤ a * b at h2
      unfold L
      nlinarith only [Nat.mul_le_mul_right (a*b) h2]
    have hthin : X * (L * (r*b)) ≤ (a*b)^2 := by
      change 128 * (r+1) * X * Y ≤ a^2 * b at h3
      unfold L
      nlinarith only [Nat.mul_le_mul_right b h3, Nat.zero_le (X*Y*b)]
    change a*b ≤ 128*Y*S.card
    apply Nat.le_of_mul_le_mul_left _ (show 0 < a*b from Nat.mul_pos h0 h1)
    unfold L at partial_sum hsmall hthin
    nlinarith only [partial_sum,hlow,hsmall,hthin,Nat.zero_le ((a*b)^2)]
  · intro d hd
    obtain ⟨hd,dk,df,dg⟩ := mem_filter.mp hd
    exact ⟨dk,Nat.le_of_lt_succ (mem_range.mp hd),df,dg⟩

end PrimeLayers

namespace PrimeLayers
open Finset

/- For each prime modulus, the two residue sets avoid opposite pairs.
Use the Chinese remainder theorem in its injective direction, so no
choice of a representative in each simultaneous class is required. -/

private def crtResidues (C : Finset ℕ) (m : ℕ) := C.image (fun c => c % m)

private theorem crtResidueSub (C : Finset ℕ) {m : ℕ} (hm : 0 < m) :
    crtResidues C m ⊆ range m := by
  intro r hr
  obtain ⟨a, _, rfl⟩ := mem_image.mp hr
  exact mem_range.mpr (Nat.mod_lt _ hm)

private theorem crtPairCount (C : Finset ℕ) {m n : ℕ} (h : m.Coprime n) :
    (crtResidues C (m*n)).card ≤ (crtResidues C m).card * (crtResidues C n).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun r => (r % m, r % n))
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    apply mem_product.mpr
    simp only [Nat.mod_mod_of_dvd x (dvd_mul_right m n),
      Nat.mod_mod_of_dvd x (dvd_mul_left n m)]
    exact ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hx⟩
  · intro r hr s hs hq
    have e : r ≡ s [MOD m*n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul h).mp (Prod.mk.inj hq)
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    obtain ⟨y, _, rfl⟩ := mem_image.mp hs
    simpa [Nat.ModEq] using e

private theorem crtLiftCount (C : Finset ℕ) {m X : ℕ} (_hm : 0 < m)
    (hX : m ≤ X) (hC : ∀ c ∈ C, c ≤ X) :
    C.card * m ≤ 2 * X * (crtResidues C m).card := by
  have hc : C.card ≤ ((range (X/m + 1)) ×ˢ crtResidues C m).card := by
    apply card_le_card_of_injOn (fun c => (c / m, c % m))
    · intro c hh
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (hC c hh))), mem_image_of_mem _ hh⟩
    · intro a _ b _ heq
      obtain ⟨he,hf⟩ := Prod.mk.inj heq
      have ha := Nat.mod_add_div a m
      rw [he,hf,Nat.mod_add_div] at ha
      exact ha.symm
  rw [card_product, card_range] at hc
  have hq : (X/m + 1) * m ≤ 2 * X := by
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self X m) hX
  calc
    C.card * m ≤ ((X/m+1) * (crtResidues C m).card) * m := Nat.mul_le_mul_right _ hc
    _ = (X/m+1) * m * (crtResidues C m).card := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hq

private def crtOpp (p r : ℕ) := if r = 0 then 0 else p - r

private theorem crtOpposite (A B : Finset ℕ) {p : ℕ} (hp : 0 < p)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ p ∣ a+b) :
    2 * (crtResidues A p).card * (crtResidues B p).card ≤ p*p := by
  let S := (crtResidues B p).image (crtOpp p)
  have hc : S.card = (crtResidues B p).card := by
    apply card_image_of_injOn
    intro x hx y hy he
    have h₁ := mem_range.mp (crtResidueSub B hp hx)
    have h₂ := mem_range.mp (crtResidueSub B hp hy)
    unfold crtOpp at he
    split_ifs at he <;> omega
  have hs : S ⊆ range p := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    unfold crtOpp
    split <;> omega
  have hd : Disjoint (crtResidues A p) S := by
    apply disjoint_left.mpr
    intro x ha hb
    obtain ⟨a,ha₂,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he⟩ := mem_image.mp hb
    obtain ⟨b,hb₂,rfl⟩ := mem_image.mp hy
    refine sep a ha₂ b hb₂ (Nat.dvd_of_mod_eq_zero ?_)
    rw [Nat.add_mod, ← he]
    have := Nat.mod_lt b hp
    unfold crtOpp
    split
    · rename_i h
      rw [h]; simp
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  have hsum := card_le_card (union_subset (crtResidueSub A hp) hs)
  rw [card_union_of_disjoint hd,hc,card_range] at hsum
  nlinarith [Nat.mul_le_mul hsum hsum]

private theorem crtProduct (A B P : Finset ℕ)
    (hp : ∀ p ∈ P, Nat.Prime p)
    (sep : ∀ p ∈ P, ∀ a ∈ A, ∀ b ∈ B, ¬ p ∣ a+b) :
    let M := ∏ p ∈ P, p
    2^P.card * (crtResidues A M).card * (crtResidues B M).card ≤ M*M := by
  induction P using Finset.induction_on with
  | empty =>
    have hA := card_le_card (crtResidueSub A (show 0 < 1 by decide))
    have hB := card_le_card (crtResidueSub B (show 0 < 1 by decide))
    simpa using Nat.mul_le_mul hA hB
  | @insert p P hnot ih =>
    let M := ∏ q ∈ P, q
    have hpp := hp p (mem_insert_self _ _)
    have hs : ∀ q ∈ P, Nat.Prime q := fun q hq => hp q (mem_insert_of_mem hq)
    have hco : p.Coprime M := by
      exact Nat.Coprime.prod_right (fun q hq =>
        (Nat.coprime_primes hpp (hs q hq)).mpr (by rintro rfl; contradiction))
    have hi := ih hs (fun q hq => sep q (mem_insert_of_mem hq))
    have hj := crtOpposite A B hpp.pos (sep p (mem_insert_self _ _))
    dsimp only
    rw [card_insert_of_notMem hnot, prod_insert hnot, pow_succ]
    calc
      _ ≤ (2^P.card * 2) * ((crtResidues A p).card * (crtResidues A M).card) *
          ((crtResidues B p).card * (crtResidues B M).card) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (crtPairCount A hco)) (crtPairCount B hco)
      _ = (2 * (crtResidues A p).card * (crtResidues B p).card) *
          (2^P.card * (crtResidues A M).card * (crtResidues B M).card) := by ring
      _ ≤ p*p * (M*M) := Nat.mul_le_mul hj hi
      _ = (p*M)*(p*M) := by ring

private theorem crtPrimes (L : ℕ) :
    ∃ P : Finset ℕ, P.card = L ∧ ∀ p ∈ P, Nat.Prime p ∧ p ≤ 2^L := by
  induction L with
  | zero => exact ⟨∅, by simp⟩
  | succ L ih =>
    obtain ⟨P,hP,h⟩ := ih
    obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^L) (by positivity)
    have hn : p ∉ P := fun e => hl.not_ge (h p e).2
    refine ⟨insert p P, by rw [card_insert_of_notMem hn, hP], ?_⟩
    intro q hq
    rw [pow_succ']
    rcases mem_insert.mp hq with rfl | e
    · exact ⟨hp,hu⟩
    · exact ⟨(h q e).1, (h q e).2.trans (hl.le.trans hu)⟩

/-- If every column contains very few composite sums, then one side must be
small. Delete the exceptional rows for one representative of each column
residue. Survivors avoid the opposite residues modulo every selected prime. -/
private theorem crtBound (A B : Finset ℕ) (X Y L e : ℕ)
    (hx : 2^(4*(L+1)^2) ≤ X) (hy : 2^(4*(L+1)^2) ≤ Y)
    (ha : ∀ a ∈ A, 2^(L+1) < a ∧ a ≤ X) (hb : ∀ b ∈ B, b ≤ Y)
    (he : e * 2^(4*(L+1)^2) * 2 ≤ A.card)
    (h : ∀ b ∈ B, (A.filter fun a => ¬ Nat.Prime (a+b)).card ≤ e) :
    A.card * B.card * 2^L ≤ 16 * X * Y := by
  classical
  obtain ⟨P,hP,hp⟩ := crtPrimes L
  let M := ∏ p ∈ P, p
  have hm : 0 < M := Finset.prod_pos fun p hq => (hp p hq).1.pos
  have hu : M ≤ 2^(4*(L+1)^2) := by
    calc
      M ≤ ∏ _p ∈ P, 2^L := Finset.prod_le_prod' fun p hq => (hp p hq).2
      _ = 2^(L*L) := by rw [prod_const,hP,pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
  let bad (r : ℕ) := A.filter fun a => ∃ p ∈ P, p ∣ a+r
  let S := (crtResidues B M).biUnion bad
  let C := A \ S
  have hbad : ∀ r ∈ crtResidues B M, (bad r).card ≤ e := by
    intro r hr
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    refine le_trans (card_le_card ?_) (h b hb)
    intro a ha'
    obtain ⟨ha',p,hq,hdiv⟩ := mem_filter.mp ha'
    refine mem_filter.mpr ⟨ha',fun hpr => ?_⟩
    have hd : p ∣ M := Finset.dvd_prod_of_mem _ hq
    have eq : b % M ≡ b [MOD p] := Nat.mod_mod_of_dvd b hd
    have hd' : p ∣ a+b := ((Nat.ModEq.refl a).add eq).dvd_iff (dvd_refl _)
      |>.mp hdiv
    have heq := (Nat.prime_dvd_prime_iff_eq (hp p hq).1 hpr).mp hd'
    have h₁ := (ha a ha').1
    have h₂ := (hp p hq).2
    rw [pow_succ] at h₁
    omega
  have hs : S.card ≤ e * 2^(4*(L+1)^2) := by
    calc
      S.card ≤ ∑ r ∈ crtResidues B M, (bad r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ crtResidues B M, e := sum_le_sum hbad
      _ = e * (crtResidues B M).card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ (le_trans
        (by simpa using card_le_card (crtResidueSub B hm) :
          (crtResidues B M).card ≤ M) hu)
  have hc : A.card ≤ C.card * 2 := by
    have hcard : A.card ≤ C.card + S.card := card_le_card_sdiff_add_card
    omega
  have hsep : ∀ p ∈ P, ∀ a ∈ C, ∀ b ∈ B, ¬ p ∣ a+b := by
    intro p hq a hca b hbb hdiv
    obtain ⟨hA,hS⟩ := mem_sdiff.mp hca
    have hd : p ∣ M := Finset.dvd_prod_of_mem _ hq
    have eq : b % M ≡ b [MOD p] := Nat.mod_mod_of_dvd b hd
    apply hS
    refine mem_biUnion.mpr ⟨b % M,mem_image_of_mem _ hbb,?_⟩
    exact mem_filter.mpr ⟨hA,p,hq,(((Nat.ModEq.refl a).add eq).dvd_iff (dvd_refl _)).mpr hdiv⟩
  have hprod := crtProduct C B P (fun p hq => (hp p hq).1) hsep
  rw [hP] at hprod
  have hC := crtLiftCount C hm (hu.trans hx)
    (fun c hcc => (ha c (mem_sdiff.mp hcc).1).2)
  have hB := crtLiftCount B hm (hu.trans hy) hb
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hm hm)
  calc
    _ ≤ C.card * 2 * B.card * 2^L * (M*M) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    _ = (C.card*M) * (B.card*M) * (2 * 2^L) := by ring
    _ ≤ (2*X*(crtResidues C M).card) * (2*Y*(crtResidues B M).card) * (2 * 2^L) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hC hB)
    _ = 8*X*Y * (2^L * (crtResidues C M).card * (crtResidues B M).card) := by ring
    _ ≤ 16*X*Y * (M*M) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))) hprod

end PrimeLayers
namespace PrimeLayers
open OMA.S_oeis_a329576

/-- A prefix-closed limit construction. At each step we minimize among all
infinite witnesses that still agree on the prefix already chosen. -/
private theorem leastByLimits (F : (ℕ → ℕ) → Prop)
    (closed : ∀ c, (∀ n : ℕ, ∃ d, F d ∧ ∀ j < n, d j = c j) → F c)
    (h : ∃ c, F c) :
    ∃ c, F c ∧ ∀ d, F d → ¬ ∃ i, (∀ j < i, d j = c j) ∧ d i < c i := by
  classical
  let T := {f // F f}
  have greedy (i : ℕ) (u : T) :
      ∃ v : T, (∀ j < i, v.val j = u.val j) ∧
        ∀ d, F d → (∀ j < i, d j = u.val j) → v.val i ≤ d i := by
    let Q (n : ℕ) := ∃ v : T, (∀ j < i, v.val j = u.val j) ∧ v.val i = n
    have q : ∃ n, Q n := ⟨_, u, fun _ _ => rfl, rfl⟩
    obtain ⟨v,hv,he⟩ := Nat.find_spec q
    refine ⟨v,hv,fun d hd ha => ?_⟩
    rw [he]
    exact Nat.find_min' q (show Q (d i) from ⟨⟨d,hd⟩,ha,rfl⟩)
  choose next same small using greedy
  obtain ⟨x,hx⟩ := h
  let u : ℕ → T := Nat.rec (motive := fun _ => T) ⟨x,hx⟩ next
  let c (i : ℕ) := (u (i+1)).val i
  have agree (n j) (hj : j < n) : (u n).val j = c j := by
    induction n with
    | zero => omega
    | succ n ih =>
      obtain rfl|lt := (show j = n ∨ j < n by omega)
      · rfl
      · exact (same n (u n) j lt).trans (ih lt)
  refine ⟨c,closed c (fun n => ⟨_,(u n).property,agree n⟩),?_⟩
  rintro d hd ⟨i,hi,lt⟩
  exact lt.not_ge (small i (u i) d hd fun j hj => (hi j hj).trans (agree i j hj).symm)

private theorem makeLeast (h : ∃ c : ℕ → ℕ, Valid c) :
    ∃ c : ℕ → ℕ, Valid c ∧ LexLeast c := by
  apply leastByLimits Valid _ h
  intro c lim
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨d,v,e⟩ := lim (i+1)
    rw [← e i (by omega)]
    exact v.1 i
  · intro i j hij
    obtain ⟨d,v,e⟩ := lim (i+j+1)
    apply v.2.1
    rw [e i (by omega), e j (by omega), hij]
  · intro i
    obtain ⟨d,v,e⟩ := lim (i+6)
    rw [← v.2.2 i]
    unfold primeSums
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro p _
    rw [e (i+p.1.val) (by omega), e (i+p.2.val) (by omega)]

/-- In a six-term window, take all edges from residues 0 and 1 to 2 through 5
except the edge 1--2. The order of the endpoints depends on the window. -/
private def winEdge (r s : ℕ) : Prop :=
  (r < 2 ∧ 2 ≤ s ∧ (r ≠ 1 ∨ s ≠ 2)) ∨ (s < 2 ∧ 2 ≤ r ∧ (s ≠ 1 ∨ r ≠ 2))

private instance (r s : ℕ) : Decidable (winEdge r s) := by unfold winEdge; infer_instance

private theorem winCount (c : ℕ → ℕ)
    (e : ∀ i j : ℕ, i < j → j < i+6 →
      ((c i + c j).Prime ↔ winEdge (i%6) (j%6))) (n : ℕ) :
    primeSums c n = 7 := by
  have count : ∀ t : Fin 6, (Finset.univ.filter fun p : Fin 6 × Fin 6 =>
      p.1 < p.2 ∧ winEdge ((t.val+p.1.val)%6) ((t.val+p.2.val)%6)).card = 7 := by
    decide +kernel
  let t : Fin 6 := ⟨n % 6, by omega⟩
  have eq (k : ℕ) : (t.val + k) % 6 = (n+k) % 6 := Nat.mod_add_mod n 6 k
  rw [← count t]
  unfold primeSums
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  rw [eq, eq]
  apply and_congr_right
  intro lt
  exact e _ _ (by have := Fin.lt_def.mp lt; omega) (by omega)

private theorem makeValid (U B A V W Z : ℕ → ℕ)
    (h : ∀ i, 0 < U i ∧ U i < B i ∧ B i < U (i+1) ∧ Even (U i) ∧ Even (B i) ∧
      (∀ r ∈ [A i,V i,W i,Z i], 0 < r ∧ Odd r ∧ (r+U i).Prime ∧ (r+U (i+1)).Prime ∧
        ((r+B i).Prime ↔ r ≠ A i) ∧ ((r+B (i+1)).Prime ↔ r ≠ A i)) ∧
      [A i,V i,W i,Z i].Nodup ∧ ∀ x ∈ [A i,V i,W i,Z i],
        ∀ y ∈ [A (i+1),V (i+1),W (i+1),Z (i+1)], x < y) : ∃ c : ℕ → ℕ, Valid c := by
  let L (i : ℕ) := [A i,V i,W i,Z i]
  let o (n : ℕ) : ℕ := if n%6 = 2 then A (n/6) else
    if n%6 = 3 then V (n/6) else if n%6 = 4 then W (n/6) else Z (n/6)
  let c (n : ℕ) := if n%6 = 0 then U (n/6) else if n%6 = 1 then B (n/6) else o n
  have E (i) := (h i).2.2.2.2.2.1
  have nod (i) := (h i).2.2.2.2.2.2.1
  have rise (i) := (h i).2.2.2.2.2.2.2
  have mono : StrictMono U := strictMono_nat_of_lt_succ fun i =>
    (h i).2.1.trans (h i).2.2.1
  have above (i j : ℕ) (lt : i < j) : ∀ x ∈ L i, ∀ y ∈ L j, x < y := by
    induction j,lt using Nat.le_induction with
    | base => exact rise i
    | succ j hj ih =>
      intro x hx y hy
      exact lt_trans (ih x hx (A j) (by simp [L])) (rise j _ (by simp) y hy)
  have get (i n : ℕ) (hi : n / 6 = i) (hn : 2 ≤ n % 6) :
      c n = (L i)[n%6 - 2]'(by simp [L]; omega) := by
    rcases (show n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 by omega) with e|e|e|e <;>
      simp [c, o, e, hi, L]
  have mem (n : ℕ) (hn : 2 ≤ n%6) : c n ∈ L (n/6) := by
    rw [get _ _ rfl hn]
    exact List.getElem_mem _
  have skip (n : ℕ) (hn : 2 ≤ n%6) : c n ≠ A (n/6) ↔ n%6 ≠ 2 := by
    rw [get _ _ rfl hn]
    change (L (n/6))[n%6 - 2]'(by simp [L]; omega) ≠ (L (n/6))[0]'(by simp [L]) ↔ _
    have hs : (L (n/6)).Nodup := nod _
    rw [Ne, hs.getElem_inj_iff]
    omega
  have evenPart {n : ℕ} (e : n%6 < 2) :
      U (n/6) ≤ c n ∧ c n ≤ B (n/6) ∧ Even (c n) := by
    have le := (h (n/6)).2.1.le
    rcases (show n%6=0 ∨ n%6=1 by omega) with hz|ho
    · simpa [c,hz,le] using (h (n/6)).2.2.2.1
    · simpa [c,ho,le] using (h (n/6)).2.2.2.2.1
  have pos (n : ℕ) : 0 < c n := by
    rcases lt_or_ge (n%6) 2 with he|ho
    · exact lt_of_lt_of_le (h _).1 (evenPart he).1
    · exact (E _ _ (mem n ho)).1
  have parity (n : ℕ) : Even (c n) ↔ n%6 < 2 := by
    rcases lt_or_ge (n%6) 2 with he|ho
    · exact iff_of_true (evenPart he).2.2 he
    · exact iff_of_false (Nat.not_even_iff_odd.mpr (E _ _ (mem n ho)).2.1) (by omega)
  have distinct (i j : ℕ) (lt : i < j) : c i ≠ c j := by
    intro eq
    have same := parity i
    rw [eq, parity j] at same
    have ij : i/6 ≤ j/6 := by omega
    by_cases ie : i%6 < 2
    · have je := same.mpr ie
      rcases ij.eq_or_lt with hq|hq
      · have a : c i = U (j/6) := by simp [c, show i%6=0 by omega, hq]
        have b : c j = B (j/6) := by simp [c, show j%6=1 by omega]
        exact (h (j/6)).2.1.ne (a.symm.trans (eq.trans b))
      · exact (lt_of_le_of_lt (evenPart ie).2.1
          (((h (i/6)).2.2.1.trans_le (mono.monotone hq)).trans_le (evenPart je).1)).ne eq
    · have io : 2 ≤ i%6 := by omega
      have jo : 2 ≤ j%6 := by omega
      rcases ij.eq_or_lt with hq|hq
      · rw [get _ _ hq io, get _ _ rfl jo, (show (L (j/6)).Nodup from nod _).getElem_inj_iff] at eq
        omega
      · exact (above _ _ hq _ (mem i io) _ (mem j jo)).ne eq
  refine ⟨c,pos,?_,winCount c ?_⟩
  · intro i j eq
    exact le_antisymm (le_of_not_gt fun gt => distinct _ _ gt eq.symm)
      (le_of_not_gt fun lt => distinct _ _ lt eq)
  intro i j lt gap
  have different (hp : (c i + c j).Prime) : ¬ (i%6 < 2 ↔ j%6 < 2) := by
    intro same
    rw [← parity, ← parity j, Nat.even_iff, Nat.even_iff] at same
    have ne := distinct i j lt
    have two : 2 ∣ c i + c j := by omega
    have := (Nat.dvd_prime hp).mp two
    have := pos i
    have := pos j
    omega
  unfold winEdge
  rcases lt_or_ge (i%6) 2 with ie|io <;> rcases lt_or_ge (j%6) 2 with je|jo
  · exact iff_of_false (fun p => different p (iff_of_true ie je)) (by omega)
  · obtain ⟨_,_,p,_,q,_⟩ := E _ _ (mem j jo)
    rw [add_comm]
    have div : i/6 = j/6 := by omega
    rcases (show i%6=0 ∨ i%6=1 by omega) with hz|ho
    · have eq : c i = U (j/6) := by simp [c,hz,div]
      rw [eq]
      exact iff_of_true p (by omega)
    · have eq : c i = B (j/6) := by simp [c,ho,div]
      rw [eq, q, skip j jo]
      omega
  · obtain ⟨_,_,_,p,_,q⟩ := E _ _ (mem i io)
    have div : j/6 = i/6+1 := by omega
    rcases (show j%6=0 ∨ j%6=1 by omega) with hz|ho
    · have eq : c j = U (i/6+1) := by simp [c,hz,div]
      rw [eq]
      exact iff_of_true p (by omega)
    · have eq : c j = B (i/6+1) := by simp [c,ho,div]
      rw [eq,q,skip i io]
      omega
  · exact iff_of_false (fun p => different p (by omega)) (by omega)

private theorem makeRows (D b t a v w z : ℕ → ℕ) (h0 : 1 ≤ t 0)
    (h : ∀ i, t i < D i ∧ 0 < b i ∧ b i < D i ∧ D i ≤ t (i+1) ∧ t i ≤ t (i+1) ∧
      Even (D i) ∧ Even (b i) ∧ [a i,v i,w i,z i].Nodup ∧ ∀ r ∈ [a i,v i,w i,z i],
      8*t i < r ∧ r ≤ t (i+1) ∧ r.Prime ∧ (r+D i).Prime ∧
      ((r+b i).Prime ↔ r ≠ a i) ∧ ((r + D i + b (i+1)).Prime ↔ r ≠ a i)) :
    ∃ c : ℕ → ℕ, Valid c := by
  let U : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 2 fun i x => x+D i
  have us (i) : U (i+1) = U i + D i := rfl
  have good (i) : 1 ≤ t i ∧ 0 < U i ∧ U i ≤ 2*t i ∧ Even (U i) := by
    induction i with
    | zero =>
      change 1 ≤ t 0 ∧ 0 < 2 ∧ 2 ≤ 2*t 0 ∧ Even (2 : ℕ)
      exact ⟨h0, by decide, by omega, by decide⟩
    | succ i ih =>
      rw [us]
      obtain ⟨_,_,_,hd,_,ed,_,_,e⟩ := h i
      obtain ⟨l,r,_⟩ := e (a i) (by simp)
      exact ⟨by omega,by omega,by omega,ih.2.2.2.add ed⟩
  let A (i : ℕ) := a i - U i
  let V (i : ℕ) := v i - U i
  let W (i : ℕ) := w i - U i
  let Z (i : ℕ) := z i - U i
  have lift (i r : ℕ) (hr : r ∈ [A i,V i,W i,Z i]) :
      r+U i ∈ [a i,v i,w i,z i] := by
    obtain ⟨_,_,_,_,_,_,_,_,e⟩ := h i
    have hu := good i
    simp only [A, V, W, Z, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    obtain rfl|rfl|rfl|rfl := hr
    · exact Or.inl (Nat.sub_add_cancel (by have := (e (a i) (by simp)).1; omega))
    · exact Or.inr (Or.inl (Nat.sub_add_cancel (by have := (e (v i) (by simp)).1; omega)))
    · exact Or.inr (Or.inr (Or.inl (Nat.sub_add_cancel (by have := (e (w i) (by simp)).1; omega))))
    · exact Or.inr (Or.inr (Or.inr (Nat.sub_add_cancel (by have := (e (z i) (by simp)).1; omega))))
  apply makeValid U (fun i => U i + b i) A V W Z
  intro i
  obtain ⟨_,hb,hbd,_,_,_,eb,nd,e⟩ := h i
  obtain ⟨ht,hu,hu',eu⟩ := good i
  refine ⟨hu, by omega, by rw [us]; omega,eu,eu.add eb,?_,?_,?_⟩
  · intro r hr
    obtain ⟨hl,_,p,pd,pb,pdb⟩ := e _ (lift i r hr)
    have ha := (e (a i) (by simp)).1
    have ne : r+U i ≠ a i ↔ r ≠ A i := by unfold A; omega
    have odd := p.odd_of_ne_two (by omega)
    rw [Nat.odd_iff] at odd
    rw [Nat.even_iff] at eu
    refine ⟨by omega, Nat.odd_iff.mpr (by omega), p, ?_, ?_, ?_⟩
    · rw [us, ← add_assoc]
      exact pd
    · rw [← add_assoc, pb, ne]
    · rw [us, ← add_assoc, ← add_assoc, pdb, ne]
  · have := (e (a i) (by simp)).1
    have := (e (v i) (by simp)).1
    have := (e (w i) (by simp)).1
    have := (e (z i) (by simp)).1
    simp only [A, V, W, Z, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true] at nd ⊢
    omega
  · intro x hx y hy
    have ub := (e _ (lift i x hx)).2.1
    have lb := ((h (i+1)).2.2.2.2.2.2.2.2 _ (lift _ y hy)).1
    have := good (i+1)
    omega

private theorem makeChains (D t : ℕ → ℕ) (G : ℕ → ℕ → Prop) (h0 : 1 ≤ t 0)
    (g0 : ∃ b, G 0 b) (h : ∀ i b, G i b → ∃ b' a v w z : ℕ, G (i+1) b' ∧
      t i < D i ∧ 0 < b ∧ b < D i ∧ D i ≤ t (i+1) ∧ t i ≤ t (i+1) ∧
      Even (D i) ∧ Even b ∧ [a,v,w,z].Nodup ∧ ∀ r ∈ [a,v,w,z],
      8*t i < r ∧ r ≤ t (i+1) ∧ r.Prime ∧ (r+D i).Prime ∧
      ((r+b).Prime ↔ r ≠ a) ∧ ((r + D i + b').Prime ↔ r ≠ a)) :
    ∃ c : ℕ → ℕ, Valid c := by
  choose next a v w z good rem using h
  obtain ⟨x,hx⟩ := g0
  let B : (i : ℕ) → {b // G i b} := Nat.rec (motive := fun i => {b // G i b})
    ⟨x,hx⟩ (fun i b => ⟨next i b.val b.property, good i b.val b.property⟩)
  exact makeRows D (fun i => (B i).val) t
    (fun i => a i (B i).val (B i).property)
    (fun i => v i (B i).val (B i).property)
    (fun i => w i (B i).val (B i).property)
    (fun i => z i (B i).val (B i).property) h0 (fun i => rem i (B i).val (B i).property)
end PrimeLayers
open Finset
namespace PrimeLayers

/- The layer indexed by n lies above 8 · 2^(n^6), and ends at 2^((n+1)^6).
The polynomial in the exponent allows two successive sieve arguments, while
the densities needed for the pairs of primes remain exponential in n. -/
private def E (n : ℕ) := 2 ^ n
private def Z (n : ℕ) := E (n ^ 6)
private def X (n : ℕ) := Z (n + 1)
private def wt (n : ℕ) := 65536 * n ^ 2
private def Large (n : ℕ) := 1000000000 ≤ n ∧ 4 * (n + 1) ^ 6 ≤ E n

private theorem largeTail : ∃ N : ℕ, ∀ n ≥ N, Large n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt 6 (show (1:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num)))
  refine ⟨max N 1000000000, fun n hn => ⟨(le_max_right ..).trans hn, ?_⟩⟩
  have a : ((↑(n+1 : ℕ) : ℝ) ^ 6) / 2 ^ (n + 1) < 1 / 8 :=
    hN (n + 1) (by omega)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ (2:ℝ) n] at a
  unfold E
  exact_mod_cast (show 4 * ((↑(n+1 : ℕ) : ℝ) ^ 6) ≤ (2:ℝ)^n by linarith)

private theorem ep (n : ℕ) : 0 < E n := by unfold E; positivity
private theorem em {a b : ℕ} (h : a ≤ b) : E a ≤ E b :=
  Nat.pow_le_pow_right (by decide) h
private theorem elt {a b : ℕ} (h : a < b) : E a < E b :=
  pow_lt_pow_right₀ (by decide) h
private theorem pe (a b : ℕ) : E a * E b = E (a+b) := (pow_add _ _ _).symm
private theorem xp (n : ℕ) : 0 < X n := ep _

private theorem growth {n : ℕ} (h : Large n) : E (256*(n+1)) * Z n ≤ X n := by
  unfold X Z
  rw [pe]
  apply em
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
  ring_nf
  omega

private theorem size_sieve {n : ℕ} (h : Large n) :
    4 * (262144*(n+1)^2 + 1)^2 ≤ n^6 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
  ring_nf
  omega

private theorem cheb (k : ℕ) (hk : 0 < k) :
    E k ≤ k + 1 + k * (E k).primeCounting := by
  have h2 := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have he : 1 < E k := elt hk
  have he' : (1:ℝ) < ↑(E k) := by exact_mod_cast he
  have a := (div_le_iff₀ (Real.log_pos he')).mp (Chebyshev.pi_ge (E k))
  have b := Real.log_le_log (by positivity : 0 < (E k : ℝ) + 1)
    (show (E k : ℝ) + 1 ≤ (↑(E k) : ℝ) * 2 by linarith)
  rw [Real.log_mul (by positivity) (by norm_num)] at b
  have c : Real.log (E k) = k * Real.log 2 := by simp [E, Real.log_pow]
  rw [c] at a b
  have d : (↑(E k):ℝ) * Real.log 2 ≤
      ((k:ℝ) + 1 + k * (E k).primeCounting) * Real.log 2 := by linarith
  exact_mod_cast (le_of_mul_le_mul_right d h2)

private theorem prodPow {a b x y u v : ℕ}
    (h : x ≤ E a * u) (k : y ≤ E b * v) : x*y ≤ E (a+b) * (u*v) :=
  (Nat.mul_le_mul h k).trans_eq (by rw [mul_mul_mul_comm, pe])

private theorem pop {n : ℕ} (h : Large n) (A B : Finset ℕ) (Y k w : ℕ)
    (hY : X n ≤ Y) (hk : k ≤ Z n) (hw : w ≤ 3*(n+1))
    (hA : ∀ a ∈ A, a ≤ X n) (hB : ∀ b ∈ B, b ≤ Y)
    (ha : X n ≤ E (8*n) * A.card) (hb : Y ≤ E w * B.card) :
    ∃ S : Finset ℕ, X n ≤ E (16*n) * S.card ∧ ∀ d ∈ S, k < d ∧ d ≤ X n ∧
      2 < (A.filter fun a => a+d ∈ A).card ∧
      Y ≤ E (w+w+7) * (B.filter fun b => b+d ∈ B).card := by
  have pos := xp n
  have yp := pos.trans_le hY
  have h0 := Nat.pos_of_mul_pos_left (pos.trans_le ha)
  have h1 := Nat.pos_of_mul_pos_left (yp.trans_le hb)
  have hp := prodPow ha hb
  have hq := prodPow ha hp
  have hn := h.1
  have aux1 : E (8*n+w) * (128 * (k+1)) ≤ X n := by
    have hz : 0 < Z n := ep _
    refine le_trans ?_ (growth h)
    calc
      _ ≤ E (8*n+w) * (E 8 * Z n) := by
        apply Nat.mul_le_mul_left
        change 128 * (k + 1) ≤ 256 * Z n
        omega
      _ = E (8*n+w+8) * Z n := by rw [← mul_assoc, pe]
      _ ≤ _ := Nat.mul_le_mul_right _ (em (by omega))
  have aux2 : E (8*n+(8*n+w)) * (128 * (2+1)) ≤ X n := by
    refine le_trans ?_ (growth h)
    calc
      _ ≤ E (8*n+(8*n+w)) * E 9 := Nat.mul_le_mul_left _ (by decide)
      _ = E (8*n+(8*n+w)+9) := pe _ _
      _ ≤ E (256*(n+1)) := em (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (ep _)
  have h2 : 128 * (k+1) * Y ≤ A.card * B.card := by
    apply le_of_mul_le_mul_left _ (ep (8*n+w))
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ aux1).trans hp
  have h3 : 128 * (2+1) * X n * Y ≤ A.card^2 * B.card := by
    apply le_of_mul_le_mul_left _ (ep (8*n+(8*n+w)))
    rw [← mul_assoc, ← mul_assoc, sq]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ aux2)).trans (by
      simpa only [mul_assoc] using hq)
  obtain ⟨S, hS, hmem⟩ := popular A B _ _ _ _ hY hA hB h0 h1 yp h2 h3
  refine ⟨S, ?_, ?_⟩
  · apply le_of_mul_le_mul_right _ yp
    refine hp.trans ((Nat.mul_le_mul_left _ hS).trans ?_)
    calc
      _ = E (8*n+w+7) * S.card * Y := by rw [← pe (8*n+w) 7]; change _ = _ * 128 * _ * _; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (em (by omega)))
  · intro d hd
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hmem d hd
    refine ⟨hd1, hd2, hd3, ?_⟩
    apply le_of_mul_le_mul_right _ yp
    rw [sq] at hd4
    exact (prodPow hb hb).trans ((Nat.mul_le_mul_left _ hd4).trans_eq (by
      rw [← pe (w+w) 7]; change _ = _ * 128 * _ * _; ring))

private theorem even_gap {u d : ℕ} (h : 2 < u) (hp : u.Prime) (hq : (u+d).Prime) :
    Even d := by
  obtain ⟨i, hi⟩ := hp.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two (by omega)
  exact ⟨j-i, by omega⟩

private structure Band (n : ℕ) where
  d : ℕ
  A : Finset ℕ
  lo : Z n < d
  hi : d ≤ X n
  parity : Even d
  many : X n ≤ E (3*n) * A.card
  mem : ∀ a ∈ A, 8*Z n < a ∧ a ≤ X n ∧ a.Prime ∧ (a+d).Prime

/-- Each layer starts with many pairs of primes sharing a single large gap. -/
private theorem bandExists {n : ℕ} (h : Large n) : Nonempty (Band n) := by
  let A := (Nat.primesLE (X n)).filter fun a => 8*Z n < a
  have hn := h.1
  have hz : 0 < Z n := ep _
  have mem : ∀ a ∈ A, 8*Z n < a ∧ a ≤ X n ∧ a.Prime := by
    intro a ha
    obtain ⟨ha', ha''⟩ := mem_filter.mp ha
    exact ⟨ha'', Nat.mem_primesLE.mp ha'⟩
  have hcard : (X n).primeCounting ≤ A.card + (8 * Z n + 1) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    calc
      _ ≤ (A ∪ range (8 * Z n + 1)).card := card_le_card (by
        intro a ha
        simp only [A, mem_union, mem_filter, ha, true_and, mem_range]
        omega)
      _ ≤ _ := (card_union_le _ _).trans_eq (by rw [card_range])
  have den : X n ≤ E n * A.card := by
    let k := (n+1)^6
    have hk : 0 < k := by unfold k; positivity
    have hh : 4*k ≤ E n := h.2
    have hc : X n ≤ k+1 + k * (X n).primeCounting := cheb k hk
    have hx : 32*k*Z n ≤ X n := by
      refine le_trans ?_ (growth h)
      apply Nat.mul_le_mul_right
      have ha := Nat.mul_le_mul_left 8 hh
      have hb : 8 * E n = E (3+n) := pe 3 n
      rw [hb] at ha
      exact le_trans (by linarith : 32*k ≤ E (3+n)) (em (by omega))

    have hc' := Nat.mul_le_mul_left k hcard
    have hz' := Nat.mul_le_mul_left k (show 1 ≤ Z n by omega)
    have hh' := Nat.mul_le_mul_right A.card hh
    nlinarith only [hc, hx, hc', hh', hz', hk, Nat.zero_le (k*Z n)]
  have den' := den.trans (Nat.mul_le_mul_right A.card (em (show n ≤ 8*n by omega)))
  obtain ⟨S, hS, hmem⟩ :=
    pop h A A (X n) (Z n) n le_rfl le_rfl (by omega) (fun a ha => (mem a ha).2.1)
      (fun a ha => (mem a ha).2.1) den' den
  obtain ⟨d, hd⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((xp n).trans_le hS))
  obtain ⟨hlo, hhi, hpos, hd'⟩ := hmem d hd
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (A.filter fun a => a+d ∈ A).card by omega)
  obtain ⟨ha₁, ha₂⟩ := mem_filter.mp ha
  have hgt := (mem a ha₁).1
  have he := even_gap (by omega : 2 < a) (mem a ha₁).2.2 (mem _ ha₂).2.2
  refine ⟨⟨d, _, hlo, hhi, he, hd'.trans (Nat.mul_le_mul_right _ (em (by omega))), ?_⟩⟩
  intro t ht
  obtain ⟨h₁, h₂⟩ := mem_filter.mp ht
  exact ⟨(mem _ h₁).1, (mem _ h₁).2.1, (mem _ h₁).2.2, (mem _ h₂).2.2⟩

/-- Retain many shifts for which at least e+1 sums are composite. -/
private theorem sieve (A S : Finset ℕ) (X Y w v L e : ℕ)
    (hx : E (4*(L+1)^2) ≤ X) (hy : E (4*(L+1)^2) ≤ Y)
    (ha : ∀ a ∈ A, E (L+1) < a ∧ a ≤ X) (hb : ∀ b ∈ S, b ≤ Y)
    (he : e * E (4*(L+1)^2) * 2 ≤ A.card)
    (hd : X ≤ E w * A.card) (hg : Y ≤ E v * S.card)
    (hl : w + (v+1) + 4 < L) :
    ∃ T ⊆ S, Y ≤ E (v+1) * T.card ∧
      ∀ t ∈ T, e < (A.filter fun a => ¬ Nat.Prime (a+t)).card := by
  let T := S.filter fun t => e < (A.filter fun a => ¬ Nat.Prime (a+t)).card
  refine ⟨T, filter_subset .., ?_, fun _ ht => (mem_filter.mp ht).2⟩
  let B := S \ T
  have hb' : ∀ b ∈ B, b ≤ Y := fun b h => hb b (mem_sdiff.mp h).1
  have bad : ∀ b ∈ B, (A.filter fun a => ¬ Nat.Prime (a+b)).card ≤ e := by
    intro b h
    obtain ⟨h1, h2⟩ := mem_sdiff.mp h
    exact le_of_not_gt (fun h => h2 (mem_filter.mpr ⟨h1,h⟩))
  by_contra! h
  have hB : Y ≤ E (v+1) * B.card := by
    have q : B.card + T.card = S.card := card_sdiff_add_card_eq_card (filter_subset ..)
    rw [← q, mul_add] at hg
    rw [← pe, mul_right_comm, show E 1 = 2 from rfl] at h ⊢
    omega
  have hprod := prodPow hd hB
  have hbound := crtBound A B X Y L e hx hy ha hb' he bad
  have hxy := Nat.mul_pos ((ep _).trans_le hx) ((ep _).trans_le hy)
  have hc := Nat.pos_of_mul_pos_left (hxy.trans_le hprod)
  have k := Nat.mul_lt_mul_of_pos_right (elt hl) hc
  rw [← pe] at k
  change E _ * 16 * _ < _ at k
  have k' := Nat.mul_le_mul_left 16 hprod
  unfold E at *
  nlinarith only [k, hbound, k']

private theorem zx (n : ℕ) : Z n ≤ X n :=
  em (Nat.pow_le_pow_left (by omega) _)

private theorem tdiff (n : ℕ) : 64*(n+1) ≤ 262144*(n+1)^2 := by nlinarith
private theorem vdiff (n : ℕ) :
    4*(64*(n+1)+1)^2 + 1 + 3*(n+1) ≤ wt (n+1) := by
  unfold wt
  nlinarith

private theorem coord {n : ℕ} (hn : Large n) (P Q S : Finset ℕ)
    (hp : ∀ a ∈ P, 8*Z (n+1) < a ∧ a ≤ X (n+1))
    (hq : ∀ a ∈ Q, 8*Z n < a ∧ a ≤ 2*X n)
    (hs : ∀ b ∈ S, b ≤ X n)
    (pd : X (n+1) ≤ E (3*(n+1)) * P.card)
    (qd : X n ≤ E (wt n) * Q.card)
    (sd : X n ≤ E (16*n) * S.card) :
    ∃ b ∈ S, X (n+1) ≤ E (wt (n+1)) * (P.filter fun a => ¬ Nat.Prime (a+b)).card ∧
      ∃ q ∈ Q, ¬ Nat.Prime (q+b) := by
  let L := 64*(n+1)
  let K := 262144*(n+1)^2
  let e := X (n+1) / E (wt (n+1))
  have hlk : L ≤ K := tdiff n
  have largeK : E (4*(K+1)^2) ≤ Z n := em (size_sieve hn)
  have largeL : E (4*(L+1)^2) ≤ Z n := le_trans (em (by gcongr)) largeK
  have minK : E (K+1) ≤ Z n := le_trans (em (by nlinarith)) largeK
  have minL : E (L+1) ≤ Z (n+1) :=
    (em (show L+1 ≤ K+1 by omega)).trans (minK.trans (zx n))

  have ha : e * E (4*(L+1)^2) * 2 ≤ P.card := by
    apply le_of_mul_le_mul_left _ (ep (3*(n+1)))
    refine le_trans ?_ pd
    calc
      _ = e * E (4*(L+1)^2 + 1 + 3*(n+1)) := by
        rw [← pe, ← pe]
        change _ = _ * (_ * 2 * _)
        ring
      _ ≤ e * E (wt (n+1)) := Nat.mul_le_mul_left _ (em (vdiff n))
      _ ≤ _ := Nat.div_mul_le_self _ _
  have hx := largeL.trans (zx n)
  obtain ⟨T, ht, ht', ht''⟩ :=
    sieve P S (X (n+1)) (X n) (3*(n+1)) (16*n) L e (hx.trans (zx (n+1))) hx
      (fun p h => ⟨minL.trans_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans_lt
        (hp p h).1), (hp p h).2⟩) hs ha pd sd (by unfold L; omega)
  have hc : 2*X n ≤ E (wt n+1) * Q.card := by
    rw [add_comm, ← pe, mul_assoc]
    exact Nat.mul_le_mul_left 2 qd
  have hh := largeK.trans (zx n)
  obtain ⟨U, hu, hu', hu''⟩ :=
    sieve Q T (2*X n) (X n) (wt n+1) (16*n+1) K 0 (by omega) hh
      (fun q h => ⟨minK.trans_lt ((Nat.le_mul_of_pos_left _ (by decide : 0 < 8)).trans_lt
        (hq q h).1), (hq q h).2⟩) (fun b h => hs b (ht h)) (by simp) hc ht'
      (by unfold K wt; nlinarith)

  obtain ⟨b, hb⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((xp n).trans_le hu'))
  obtain ⟨q,hq⟩ := card_pos.mp (hu'' b hb)
  refine ⟨b, ht (hu hb), ?_, q, mem_filter.mp hq⟩
  have cmp := (Nat.div_lt_iff_lt_mul (ep _)).mp (ht'' b (hu hb))
  exact le_of_lt (by rwa [mul_comm] at cmp)

private def admissible {n : ℕ} (F : Band n) (b : ℕ) : Prop :=
  0 < b ∧ b < F.d ∧ Even b ∧
  X n ≤ E (8*n) * (F.A.filter fun p => Nat.Prime (p+b)).card ∧
  X n ≤ E (wt n) * (F.A.filter fun p => ¬ Nat.Prime (p+b)).card

/-- An admissible shift in the next layer is chosen to work simultaneously
on three of the current prime rows and one of the current composite rows. -/
private theorem transfer {n : ℕ} (h : Large n) (F : Band n) (G : Band (n+1))
    (P Q : Finset ℕ) (ps : P ⊆ F.A) (qs : Q ⊆ F.A)
    (pd : X n ≤ E (8*n) * P.card) (qd : X n ≤ E (wt n) * Q.card) :
    ∃ b, admissible G b ∧ 2 < (P.filter fun p => p+b ∈ P).card ∧
      ∃ q ∈ Q, ¬ Nat.Prime (q+F.d+b) := by
  obtain ⟨S, hS, hm⟩ :=
    pop h P G.A (X (n+1)) 0 (3*(n+1)) (zx (n+1)) (Nat.zero_le _) le_rfl
      (fun p hp => (F.mem _ (ps hp)).2.1) (fun a ha => (G.mem _ ha).2.1) pd G.many
  let R := Q.image fun q => q+F.d
  have rc : R.card = Q.card := card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h)
  have rh : ∀ a ∈ R, 8*Z n < a ∧ a ≤ 2*X n := by
    intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    obtain ⟨hl,hu,_⟩ := F.mem _ (qs hq)
    have := F.hi
    omega

  obtain ⟨b,hb,bd,r,hr,hr'⟩ :=
    coord h G.A R S (fun a ha => ⟨(G.mem _ ha).1, (G.mem _ ha).2.1⟩)
      rh (fun b hb => (hm _ hb).2.1) G.many (by rw [rc]; exact qd) hS
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
  obtain ⟨hpos,hb',hc,hd⟩ := hm _ hb
  obtain ⟨p,hp⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) hc)
  obtain ⟨hp',hp''⟩ := mem_filter.mp hp
  have hh := F.mem _ (ps hp')
  have hz : 0 < Z n := ep _
  have hev := even_gap (by omega : 2 < p) hh.2.2.1 (F.mem _ (ps hp'')).2.2.1
  refine ⟨b, ⟨hpos,hb'.trans_lt G.lo,hev,?_,bd⟩,hc,q,hq,hr'⟩
  have hn := h.1
  refine hd.trans (Nat.mul_le_mul (em (by omega)) (card_le_card ?_))
  intro p hp
  obtain ⟨h₁, h₂⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨h₁, (G.mem _ h₂).2.2.1⟩

private theorem advance {n : ℕ} (h : Large n) (F : Band n) (G : Band (n+1)) (b : ℕ)
    (hb : admissible F b) :
    ∃ b' a v w z : ℕ, admissible G b' ∧ Z n < F.d ∧ 0 < b ∧ b < F.d ∧
      F.d ≤ Z (n+1) ∧ Z n ≤ Z (n+1) ∧ Even F.d ∧ Even b ∧ [a,v,w,z].Nodup ∧
      ∀ r ∈ [a,v,w,z], 8*Z n < r ∧ r ≤ Z (n+1) ∧ r.Prime ∧ (r+F.d).Prime ∧
        ((r+b).Prime ↔ r ≠ a) ∧ ((r + F.d + b').Prime ↔ r ≠ a) := by
  let P := F.A.filter fun p => Nat.Prime (p+b)
  let Q := F.A.filter fun p => ¬ Nat.Prime (p+b)
  obtain ⟨hl, hm, he, pd, qd⟩ := hb
  obtain ⟨c, hc, hp, a, ha, hac⟩ := transfer h F G P Q
    (filter_subset ..) (filter_subset ..) pd qd
  let R := P.filter fun p => p+c ∈ P
  obtain ⟨v, w, z, hv, hw, hz, hvw, hvz, hwz⟩ := two_lt_card_iff.mp hp
  obtain ⟨ha', hab⟩ := mem_filter.mp ha
  have good : ∀ r ∈ R, r ∈ F.A ∧ (r+b).Prime ∧ (r+F.d+c).Prime ∧ a ≠ r := by
    intro r hr
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hr
    obtain ⟨h₃, h₄⟩ := mem_filter.mp h₁
    refine ⟨h₃,h₄,?_,fun eq => hab (eq.symm ▸ h₄)⟩
    rw [add_right_comm]
    exact (F.mem _ (mem_filter.mp h₂).1).2.2.2
  have ne : ∀ r ∈ R, a ≠ r := fun r hr => (good r hr).2.2.2
  refine ⟨c,a,v,w,z,hc,F.lo,hl,hm,F.hi,zx n,F.parity,he,?_,?_⟩
  · simp [ne _ hv,ne _ hw,ne _ hz,hvw,hvz,hwz]
  · intro r hr
    by_cases h' : r = a
    · subst r
      obtain ⟨h₁,h₂,h₃,h₄⟩ := F.mem _ ha'
      exact ⟨h₁,h₂,h₃,h₄,by simp [hab],by simp [hac]⟩
    · have hR : r ∈ R := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
        rcases hr with h₀|rfl|rfl|rfl
        · exact (h' h₀).elim
        · exact hv
        · exact hw
        · exact hz
      obtain ⟨hr', hpb, hpc, _⟩ := good _ hR
      obtain ⟨h₁,h₂,h₃,h₄⟩ := F.mem _ hr'
      exact ⟨h₁,h₂,h₃,h₄,iff_of_true hpb h',iff_of_true hpc h'⟩

private theorem construct : ∃ c : ℕ → ℕ, OMA.S_oeis_a329576.Valid c := by
  classical
  obtain ⟨N,hn⟩ := largeTail
  let L : (i : ℕ) → Band (N+i) := fun i =>
    Classical.choice (bandExists (hn (N+i) (by omega)))
  have seed : ∃ b, admissible (L 1) b := by
    have H := hn N le_rfl
    have v := H.1
    have pd := (L 0).many.trans (Nat.mul_le_mul_right _ (em (show 3*N ≤ 8*N by omega)))
    have qd := (L 0).many.trans (Nat.mul_le_mul_right _
      (em (show 3*N ≤ wt N by unfold wt; nlinarith)))
    obtain ⟨b,hb,_⟩ := transfer H (L 0) (L 1) (L 0).A (L 0).A
      (Subset.refl _) (Subset.refl _) pd qd
    exact ⟨b,hb⟩
  apply makeChains (fun i => (L (i+1)).d) (fun i => Z (N+(i+1)))
    (fun i => admissible (L (i+1))) (ep _) seed
  intro i b hb
  exact advance (hn _ (Nat.le_add_right _ _)) (L (i+1)) (L (i+1+1)) b hb

end PrimeLayers

theorem OMA.solution : OMA.R_oeis_a329576_R1.H1 := by
  exact PrimeLayers.makeLeast PrimeLayers.construct

