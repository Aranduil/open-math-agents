import OMAReductions.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R2
import Mathlib

/-!
# A four-equal-colors test for bounded partial sums
Liuning Peng (Magicalliuning) with OpenAI Codex (GPT-6).

For an integer walk with unit-bounded steps and uniformly sublinear
increments it is enough to bound differences of equal-length increments
whose four endpoints carry one color, for any fixed finite coloring.
The proof does not require periodicity or recurrence of the coloring.
-/
noncomputable section
namespace MonoBlocks
open Finset
variable {ι : Type} (f : ℕ → ℤ) (c : ℕ → ι)

def Bounded := ∃ b : ℕ, ∀ i, |f i| ≤ b
def Slow := ∀ i, |f (i+1)-f i| ≤ 1
def Drift := ∀ h : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ i : ℕ, |f (i+k*h)-f i| ≤ k

def FourEqual (B : ℕ) :=
  ∀ (v : ι) (i j k l : ℕ), c i = v → c j = v → c k = v → c l = v →
    i+l = j+k → |(f j - f i)-(f l - f k)| ≤ B

def win (h i : ℕ) := f (i+h)-f i

lemma moved (s : Slow f) (p k : ℕ) : |f (p+k)-f p| ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := s (p+k)
    rw [show p+k.succ=p+k+1 by omega]
    rw [abs_le] at *
    omega

lemma window_step (s : Slow f) (h t : ℕ) : |win f h (t+1) - win f h t| ≤ 2 := by
  have a := s (t+h)
  have b := s t
  unfold win
  rw [show t+1+h=t+h+1 by omega]
  rw [abs_le] at *
  omega

/-- On a finite interval, bounded oscillations within each color add up.
Split after the last occurrence of the current initial color. -/
lemma oscillation (step : ∀ t, |f (t+1)-f t| ≤ 2) (B : ℕ)
    (S : Finset ι) (p q : ℕ) (hp : p ≤ q)
    (seen : ∀ i, p ≤ i → i ≤ q → c i ∈ S)
    (same : ∀ i j, p ≤ i → i ≤ q → p ≤ j → j ≤ q → c i = c j → |f i-f j| ≤ B) :
    |f q - f p| ≤ (S.card:ℤ) * (B+2) := by
  classical
  induction S using Finset.strongInductionOn generalizing p with
  | _ S ih =>
    have h0 := seen p le_rfl hp
    let A := (Icc p q).filter (fun i => c i = c p)
    have ha : A.Nonempty := ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hp⟩,rfl⟩⟩
    let t := A.max' ha
    have ht : t ∈ A := max'_mem _ _
    obtain ⟨htb,htc⟩ := mem_filter.mp ht
    obtain ⟨l,r⟩ := mem_Icc.mp htb
    have base := same t p l r le_rfl hp htc
    have dec : (S.card:ℤ) = (S.erase (c p)).card + (1:ℤ) := by
      exact_mod_cast (card_erase_add_one h0).symm
    rcases r.eq_or_lt with e|e
    · rw [← e]
      apply base.trans
      rw [dec,add_mul,one_mul]
      have z : (0:ℤ) ≤ ((S.erase (c p)).card:ℤ) * (B+2) := by positivity
      linarith
    have sub : S.erase (c p) ⊂ S := erase_ssubset h0
    have cover (j : ℕ) (a : t+1 ≤ j) (b : j ≤ q) : c j ∈ S.erase (c p) := by
      refine mem_erase.mpr ⟨?_,seen j (by omega) b⟩
      intro h
      have hu : j ∈ A := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,b⟩,h⟩
      have : j ≤ t := le_max' A j hu
      omega
    have tail := ih _ sub (t+1) e cover (fun i j a b g d =>
      same i j (by omega) b (by omega) d)
    have mid := step t
    rw [abs_le] at *
    rw [dec,add_mul,one_mul]
    constructor <;> linarith

/-- Arbitrarily long high intervals using only colors in S. -/
def High (S : Finset ι) :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ t, a ≤ t → t ≤ a+L → c t ∈ S ∧ L ≤ |f t|

def Dense (v : ι) (K : ℕ) :=
  ∀ L : ℕ, ∃ a : ℕ, ∀ t, a ≤ t → t ≤ a+L →
    (L:ℤ) ≤ |f t| ∧ ∃ j : Fin (K+1), c (t+j.val) = v

lemma all_high [Fintype ι] (s : Slow f) (u : ¬ Bounded f) : High f c univ := by
  intro L
  unfold Bounded at u
  push Not at u
  obtain ⟨a,ha⟩ := u (2*L)
  refine ⟨a,fun t ht top => ⟨mem_univ _,?_⟩⟩
  have g := moved f s a (t-a)
  rw [Nat.add_sub_cancel' ht] at g
  have e := abs_sub_abs_le_abs_sub (f a) (f t)
  rw [abs_sub_comm (f a) (f t)] at e
  omega

lemma dense_color (S : Finset ι) (h : High f c S) :
    ∃ v K, Dense f c v K := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨x,hx⟩ := h 0
    have h0 := (hx x le_rfl le_rfl).1
    let v := c x
    by_cases g : High f c (S.erase v)
    · exact ih _ (erase_ssubset h0) g
    unfold High at g
    push Not at g
    obtain ⟨K,hK⟩ := g
    refine ⟨v,K,fun L => ?_⟩
    obtain ⟨a,ha⟩ := h (L+K)
    refine ⟨a,fun t ht tt => ?_⟩
    have high := (ha t ht (by omega)).2
    obtain ⟨b,hb,bt,out⟩ := hK t
    have u := ha b (by omega) (by omega)
    have eq : c b=v := by
      by_contra ne
      have := out (mem_erase.mpr ⟨ne,u.1⟩)
      omega
    refine ⟨by omega, ⟨b-t,by omega⟩,?_⟩
    simpa only [Nat.add_sub_cancel' hb] using eq

lemma dense_unbounded {v : ι} {K : ℕ} (d : Dense f c v K) (L : ℕ) :
    ∃ t, c t = v ∧ (L:ℤ) ≤ |f t| := by
  obtain ⟨a,h⟩ := d (L+K)
  obtain ⟨j,hj⟩ := (h a le_rfl (by omega)).2
  have := (h (a+j.val) (by omega) (by omega)).1
  exact ⟨_,hj,by omega⟩

abbrev Pair (K : ℕ) := Fin (K+1) × Fin (K+1)
def diameter (K B : ℕ) : ℕ := Fintype.card (Pair K) * (B+4*K+2)

/-- In a stretch with a dense color, mark how far each endpoint must
shift to the right to reach that color. The pair of offsets is finite. -/
lemma within {v : ι} {K B : ℕ} (s : Slow f) (good : FourEqual f c B)
    {a L h : ℕ} (pick : ℕ → Fin (K+1))
    (hit : ∀ t, a ≤ t → t ≤ a+L → c (t+(pick t).val) = v)
    {p q : ℕ} (p0 : a ≤ p) (_p1 : p+h ≤ a+L) (_q0 : a ≤ q) (q1 : q+h ≤ a+L)
    (le : p ≤ q) :
    |win f h q - win f h p| ≤ diameter K B := by
  let col : ℕ → Pair K := fun t => (pick t,pick (t+h))
  have equal (i j : ℕ) (l : p ≤ i) (r : i ≤ q) (u : p ≤ j) (w : j ≤ q) (e : col i=col j) :
      |win f h i-win f h j| ≤ (↑(B+4*K:ℕ):ℤ) := by
    have e0 : (pick i).val = (pick j).val := congrArg (fun x : Pair K => x.1.val) e
    have e1 : (pick (i+h)).val = (pick (j+h)).val := congrArg (fun x : Pair K => x.2.val) e
    have g := good v _ _ _ _
      (hit i (by omega) (by omega)) (hit (i+h) (by omega) (by omega))
      (hit j (by omega) (by omega)) (hit (j+h) (by omega) (by omega)) (by omega)
    have b (t : ℕ) : |f (t+(pick t).val)-f t| ≤ K :=
      (moved f s _ _).trans (by exact_mod_cast (show (pick t).val ≤ K by omega))
    have e2 := b i
    have e3 := b j
    have e4 := b (i+h)
    have e5 := b (j+h)
    unfold win
    rw [abs_le] at *
    omega
  have o := oscillation (win f h) col (window_step f s h) (B+4*K) univ p q le
    (fun _ _ _ => mem_univ _) equal
  rw [card_univ] at o
  unfold diameter
  push_cast at o ⊢
  exact o

end MonoBlocks
end
/-!
# A four-endpoint reduction for bounded walks
Liuning Peng (Magicalliuning), assisted by OpenAI Codex (GPT-6).
-/
noncomputable section
namespace MonoBlocks
open Finset
variable {ι : Type} (f : ℕ → ℤ) (c : ℕ → ι)

lemma near_mean (h a k : ℕ) (x : ℤ) (D : ℕ)
    (hk : 0 < k) (d : |f (a+k*h)-f a| ≤ k)
    (w : ∀ j < k, |win f h (a+j*h) - x| ≤ D) :
    |x| ≤ (D:ℤ)+1 := by
  have t (l : ℕ) (hl : l ≤ k) : |f (a+l*h)-f a-l*x| ≤ (l:ℤ)*D := by
    induction l with
    | zero => simp
    | succ l ih =>
      have h1 := w l hl
      have h2 := ih (by omega)
      unfold win at h1
      rw [Nat.succ_mul,← Nat.add_assoc, Nat.cast_succ,add_mul,add_mul]
      rw [abs_le] at *
      constructor <;> linarith
  have last := t k le_rfl
  rw [abs_le] at d last ⊢
  have pos : (0:ℤ)<k := by exact_mod_cast hk
  constructor
  · apply le_of_mul_le_mul_left _ pos; linarith
  · apply le_of_mul_le_mul_left _ pos; linarith

lemma spacing {K B : ℕ} {v : ι} (slow : Slow f) (drift : Drift f)
    (good : FourEqual f c B) (dense : Dense f c v K) (M : ℕ) :
    ∃ mask : ℕ → Fin (K+1), ∀ p q : ℕ, p ≤ M → q ≤ M → p ≤ q →
        c p = v → c q = v → mask p = mask q →
        |f q-f p| ≤ (diameter K B:ℤ)+1+B := by
  classical
  choose k pos mean using drift
  let L := M + (range (M+1)).sup (fun h => k h * h)
  have lm : M ≤ L := Nat.le_add_right _ _
  obtain ⟨a,ha⟩ := dense L
  have pick_exists (t : ℕ) : ∃ j : Fin (K+1), a ≤ t → t ≤ a+L → c (t+j.val) = v := by
    by_cases e : a ≤ t ∧ t ≤ a+L
    · obtain ⟨j,hj⟩ := (ha t e.1 e.2).2
      exact ⟨j,fun _ _ => hj⟩
    · exact ⟨0,fun u w => (e ⟨u,w⟩).elim⟩
  choose pick hit using pick_exists
  refine ⟨fun t => pick (a+t),fun p q pl ql pq cp cq eq => ?_⟩
  let h := q-p
  have p0 : p+h=q := Nat.add_sub_of_le pq
  let z := a+p+(pick (a+p)).val
  have z0 : a+p+(pick (a+p)).val = z := rfl
  have z1 : a+q+(pick (a+q)).val = z+h := by
    change pick (a+p) = pick (a+q) at eq
    unfold z
    rw [eq]
    omega
  have hp := hit (a+p) (by omega) (by omega)
  have hq := hit (a+q) (by omega) (by omega)
  rw [z0] at hp
  rw [z1] at hq
  have cmp := good v p q z (z+h) cp cq hp hq (by omega)
  change |(f q-f p)-win f h z| ≤ B at cmp
  by_cases short : h ≤ K
  · have b := moved f slow p h
    rw [p0] at b
    have k0 : 1 ≤ Fintype.card (Pair K) := Fintype.card_pos
    have : K ≤ diameter K B := by
      unfold diameter
      exact le_trans (by omega : K ≤ B+4*K+2) (Nat.le_mul_of_pos_left _ k0)
    omega
  have m : M + k h*h ≤ L :=
    Nat.add_le_add_left (le_sup (f:=fun r => k r*r) (mem_range.mpr (by omega : h < M+1))) M
  -- The reference window may start beyond a+M. Provide room for its shift
  -- by applying the estimate first at a+p and comparing to z at distance ≤ K.
  have far : z+h ≤ a+L := by
    have g := Nat.le_mul_of_pos_left h (pos h)
    omega
  have am : |win f h z| ≤ (diameter K B:ℤ)+1 := by
    apply near_mean f h a (k h) _ _ (pos h) (mean h a)
    intro t ht
    have endpt : a+t*h+h ≤ a+L := by
      have g := Nat.mul_le_mul_right h (show t+1 ≤ k h from ht)
      rw [Nat.add_mul, one_mul] at g
      omega
    have az : a ≤ z := by unfold z;omega
    rcases le_total (a+t*h) z with l|l
    · rw [abs_sub_comm]
      exact within f c slow good pick hit (by omega) endpt az far l
    · exact within f c slow good pick hit az far (by omega) endpt l
  rw [abs_le] at cmp am ⊢
  omega

lemma separated {v : ι} {K : ℕ} (d : Dense f c v K) (B : ℕ) :
    ∃ x : ℕ → ℕ, (∀ i, c (x i) = v) ∧
      ∀ i j, i < j → (B:ℤ) < |f (x j)-f (x i)| := by
  choose big hcol hlarge using dense_unbounded f c d
  let x : ℕ → ℕ := Nat.rec (big 0) (fun _ t => big ((f t).natAbs+B+1))
  have step (i : ℕ) : |f (x i)| + (B:ℤ) < |f (x (i+1))| := by
    change _ < |f (big ((f (x i)).natAbs+B+1))|
    have := hlarge ((f (x i)).natAbs+B+1)
    rw [Nat.cast_add, Nat.cast_add,Int.natCast_natAbs] at this
    omega
  have mono : StrictMono (fun i => |f (x i)|) := by
    apply strictMono_nat_of_lt_succ
    intro i
    have h := step i
    change |f (x i)| < |f (x (i+1))|
    omega
  refine ⟨x,?_,?_⟩
  · intro i; cases i with
    | zero => exact hcol _
    | succ i => exact hcol _
  · intro i j h
    have hj : |f (x (i+1))| ≤ |f (x j)| := mono.monotone (show i+1 ≤ j from h)
    linarith [step i,abs_sub_abs_le_abs_sub (f (x j)) (f (x i))]

theorem color_test [Fintype ι] (s : Slow f) (d : Drift f) :
    Bounded f ↔ ∃ B, FourEqual f c B := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨4*b,fun _ i j k l _ _ _ _ _ => ?_⟩
    have x := abs_le.mp (h i)
    have y := abs_le.mp (h j)
    have z := abs_le.mp (h k)
    have w := abs_le.mp (h l)
    rw [abs_le]
    omega
  · rintro ⟨B,h⟩
    by_contra nb
    obtain ⟨v,K,hK⟩ := dense_color f c univ (all_high f c s nb)
    obtain ⟨x,hx,sep⟩ := separated f c hK (diameter K B+1+B)
    let M := (range (K+2)).sup x
    obtain ⟨mask,hm⟩ := spacing f c s d h hK M
    let key : Fin (K+2) → Fin (K+1) := fun i => mask (x i.val)
    have inject : Function.Injective key := by
      have cover (i : Fin (K+2)) : x i.val ≤ M := le_sup (f:=x) (mem_range.mpr i.isLt)
      have apart (i j : Fin (K+2)) (l : i < j) (e : key i=key j) : False := by
        have q := sep i.val j.val l
        change mask (x i.val)=mask (x j.val) at e
        push_cast at q
        rcases le_total (x i.val) (x j.val) with h₁|h₁
        · exact q.not_ge (hm _ _ (cover i) (cover j) h₁ (hx _) (hx _) e)
        · rw [abs_sub_comm] at q
          exact q.not_ge (hm _ _ (cover j) (cover i) h₁ (hx _) (hx _) e.symm)
      intro i j e
      rcases lt_trichotomy i j with l|l|l
      · exact (apart i j l e).elim
      · exact l
      · exact (apart j i l e.symm).elim
    have no := Fintype.card_le_of_injective key inject
    simp only [Fintype.card_fin] at no
    omega

end MonoBlocks
end

theorem OMA.solution : OMA.R_oeis_a402155_R1_H4_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro f ι inst color step dr
  exact (MonoBlocks.color_test f color step dr).mpr
