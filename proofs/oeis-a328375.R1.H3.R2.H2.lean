import OMAReductions.R_oeis_a328375_R1_H3_R2

/-!
# A328375: a uniform bound along progressions with stride prime to five

Source: https://oeis.org/A328375
Credit: @retiredrats
Suffix method suggested by @wzwzwz9394 for consecutive exponents.
-- Source: https://lefttosolve.com/p/oeis-a328375 (via LTS Wiki)

Read the leading 3r digits of the d-digit suffix in aligned triples.
The truncated word determines the entire suffix because the missing
low part is shorter than the spacing between multiples of 2^d.
Taking fourth powers and applying LTE shows the suffix determines the
index in the progression. Only 999^r words pass the avoidance test.
-/

namespace Decimal328

open Finset

private lemma period (d m : ℕ) (h : 1 ≡ 2^m [MOD 5^d]) : 5^(d-1) ∣ m := by
  by_cases e : m=0
  · rw [e]; exact dvd_zero _
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht := h.pow 4
  rw [one_pow,← pow_mul,mul_comm m 4,pow_mul] at ht
  change 1 ≡ 16^m [MOD 5^d] at ht
  have he : 1 < 16^m := by
    simpa using (Nat.pow_lt_pow_right (by decide : 1 < 16) (by omega : 0 < m))
  have hv := (padicValNat_dvd_iff_le (by omega : 16^m-1 ≠ 0)).mp
    ((Nat.modEq_iff_dvd' he.le).mp ht)
  have hx := padicValNat.pow_sub_pow (x:=16) (y:=1) (p:=5) (by decide) (by decide)
    (by decide) (by decide) e
  have hf : padicValNat 5 (16-1) = 1 := by
    rw [show 16-1=5*3 by decide,padicValNat.mul (by decide) (by decide),
      padicValNat.self (by decide),padicValNat.eq_zero_of_not_dvd (by decide : ¬5 ∣ 3)]
  rw [one_pow,hf] at hx
  rw [hx] at hv
  exact (padicValNat_dvd_iff_le e).mpr (by omega)

private lemma injectExp {d x y : ℕ} (h : 2^x ≡ 2^y [MOD 10^d]) :
    x ≡ y [MOD 5^(d-1)] := by
  have aux {i j : ℕ} (e : 2^i ≡ 2^j [MOD 10^d]) (le : i ≤ j) :
      i ≡ j [MOD 5^(d-1)] := by
    rw [Nat.modEq_iff_dvd' le]
    apply period
    have step := e.of_dvd (pow_dvd_pow_of_dvd (by decide : 5 ∣ 10) d)
    apply Nat.ModEq.cancel_left_of_coprime
      ((by decide : Nat.Coprime 5 2).pow d i)
    rwa [mul_one,← pow_add,Nat.add_sub_of_le le]
  rcases le_total x y with l|l
  · exact aux h l
  · exact (aux h.symm l).symm

private lemma close {u v t m : ℕ} (mt : m ≤ t) (hm : 0 < m)
    (a : t ∣ u) (b : t ∣ v) (e : u/m = v/m) : u=v := by
  have aux {x y : ℕ} (l : x ≤ y) (hx : t ∣ x) (hy : t ∣ y)
      (h : x/m=y/m) : x=y := by
    by_contra! he
    have bound := Nat.le_of_dvd (by omega : 0<y-x) (Nat.dvd_sub hy hx)
    have p := Nat.mod_add_div x m
    rw [h] at p
    have := Nat.mod_add_div y m
    have := Nat.mod_lt y hm
    omega
  rcases le_total u v with l|l
  · exact aux l a b e
  · exact (aux l b a e.symm).symm

private def allowed := (range 1000).erase 777
private def words : ℕ → Finset ℕ :=
  Nat.rec {0} (fun _ t => (t ×ˢ allowed).image (fun z => z.1*1000+z.2))

private lemma word_bound (r : ℕ) : #(words r) ≤ 999^r := by
  induction r with
  | zero => exact le_of_eq (by change #({0} : Finset ℕ) = 999^0; simp)
  | succ r ih =>
    have h : allowed.card = 999 := by
      unfold allowed
      rw [card_erase_of_mem (mem_range.mpr (by decide : 777 < 1000)),card_range]
    refine card_image_le.trans ?_
    rw [card_product,h,pow_succ]
    exact Nat.mul_le_mul_right _ ih

private lemma word_mem (r n : ℕ) (l : n < 1000^r)
    (h : ∀ j : ℕ, j < r → n / 1000^j % 1000 ≠ 777) : n ∈ words r := by
  induction r generalizing n with
  | zero =>
    have hn : n=0 := by simpa using l
    subst n
    exact mem_singleton_self 0
  | succ r ih =>
    rw [pow_succ] at l
    have u := ih (n/1000) ((Nat.div_lt_iff_lt_mul (by decide)).mpr l) (by
      intro j hj
      rw [Nat.div_div_eq_div_mul,← pow_succ']
      exact h (j+1) (by omega))
    have v : n%1000 ∈ allowed :=
      mem_erase.mpr ⟨by simpa using h 0 (by omega),mem_range.mpr (Nat.mod_lt _ (by decide))⟩
    exact mem_image.mpr ⟨(n/1000,n%1000),mem_product.mpr ⟨u,v⟩,by
      dsimp; rw [mul_comm,Nat.div_add_mod]⟩

private def top (d r k : ℕ) := 2^k % 10^d / 10^(d-3*r)

private lemma gap {r d : ℕ} (budget : 5^d ≤ 1000^r ∧ 1000^r ≤ 10^d) :
    3*r ≤ d ∧ 10^(d-3*r) ≤ 2^d := by
  have h : 5^d ≤ 10^(3*r) := by rw [pow_mul]; exact budget.1
  have hr : 3*r ≤ d := (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp
    (by rw [pow_mul]; exact budget.2)
  refine ⟨hr,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 5^d)
  rw [← show 10^d=2^d*5^d by rw [← mul_pow]; rfl]
  have e := Nat.mul_le_mul_left (10^(d-3*r)) h
  rw [← pow_add,Nat.sub_add_cancel hr] at e
  exact e

private lemma top_inj {d r b s i j : ℕ} (budget : 5^d ≤ 1000^r ∧ 1000^r ≤ 10^d)
    (hb : d ≤ b) (hs : s.Coprime 5) (hi : i < 5^(d-1)) (hj : j < 5^(d-1))
    (e : top d r (b+s*i) = top d r (b+s*j)) : i=j := by
  have rem (t : ℕ) : 2^d ∣ 2^(b+s*t) % 10^d :=
    (Nat.dvd_mod_iff (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) d)).mpr
      (pow_dvd_pow 2 (by omega))
  have he := close (gap budget).2 (by positivity) (rem i) (rem j) e
  have h := injectExp (d:=d) (x:=b+s*i) (y:=b+s*j) he
  have h' : i ≡ j [MOD 5^(d-1)] := Nat.ModEq.cancel_left_of_coprime
    (hs.symm.pow_left _) (h.add_left_cancel' b)
  exact h'.eq_of_lt_of_lt hi hj

private lemma truncated {d r : ℕ} (hr : 3*r ≤ d) (k : ℕ) :
    top d r k = 2^k/10^(d-3*r) % 1000^r := by
  have e : 10^d = 10^(d-3*r) * 1000^r := by
    rw [show 1000^r = 10^(3*r) by rw [pow_mul];rfl,← pow_add,Nat.sub_add_cancel hr]
  unfold top
  rw [e,Nat.mod_mul_right_div_self]

private lemma contained {d r k : ℕ} (hr : 3*r ≤ d)
    (avoid : ∀ j : ℕ, j < r → 2^k / 10^(d-3*r+3*j) % 1000 ≠ 777) :
    top d r k ∈ words r := by
  rw [truncated hr]
  apply word_mem _ _ (Nat.mod_lt _ (by positivity))
  intro j hj
  have dvd : 1000^j * 1000 ∣ 1000^r := by rw [← pow_succ];exact pow_dvd_pow _ hj
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ dvd, Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul]
  have h := avoid j hj
  rw [pow_add,pow_mul] at h
  exact h

end Decimal328

open Decimal328 OMA.R_oeis_a328375_R1_H3_R2 Finset

theorem OMA.solution : OMA.R_oeis_a328375_R1_H3_R2.H2 := by
  intro d r b s _ budget hb hs
  classical
  let E := (range (5^(d-1))).filter (fun i => ∀ j : ℕ, j < r →
    2^(b+s*i) / 10^(d-3*r+3*j) % 1000 ≠ 777)
  refine ⟨E,?_,fun i hi => (mem_filter.mp hi).2,?_⟩
  · refine le_trans ?_ (word_bound r)
    apply card_le_card_of_injOn (fun i => top d r (b+s*i))
    · intro i hi
      exact contained (gap budget).1 (mem_filter.mp hi).2
    · intro i hi j hj e
      exact top_inj budget hb hs (mem_range.mp (mem_filter.mp hi).1)
        (mem_range.mp (mem_filter.mp hj).1) e
  · intro i hi h
    have bad : ¬ ∀ j : ℕ, j < r → 2^(b+s*i) / 10^(d-3*r+3*j) % 1000 ≠ 777 :=
      fun e => h (mem_filter.mpr ⟨mem_range.mpr hi,e⟩)
    push Not at bad
    obtain ⟨j,_,hj⟩ := bad
    exact hit _ _ hj
