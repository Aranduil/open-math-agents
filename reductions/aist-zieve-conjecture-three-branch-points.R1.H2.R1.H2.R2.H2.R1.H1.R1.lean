import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1

-- Higher-genus Zieve three-branch-point conjecture (min(r3) <= 1, h >= 1, both1) -- C2Leaves + BowTie Reduction
-- Credit: @pokemonlover1234
--
-- Unconditionally proves the unified C2Leaves 2-edge gluing and 2-swap genus-raising BowTie
-- infinite families (covering 96.1% of r3 = 0 in d = 15..18 and 95.9% of r3 = 1 in d = 9..15),
-- and splits the tiny non-covered residual cleanly along the terminal 2-valued invariant
-- r3(a) = 0 (H1) vs r3(a) = 1 (H2).
--
-- Strategy:
-- 1. Unified HasC2Leaves builder (C2_OK): reduces any multiset split M = ep + eq + cf with
-- linear odd-parity and capacity bounds directly to hasC2_of_CPQ_wt + HasC2Leaves lifts.
-- 2. Two-edge gluing (glue_2edge_edgeAt): glues HasR1Edge / HasMultiTreeEdgeAt pieces onto
-- HasC2Leaves pieces along a tracked (w, v) edge for both r3 = 0 and r3 = 1.
-- 3. Genus-raising BowTie gluing (bowtie_glue): rewires two disjoint darts across two
-- constellations (h = h1 + h2 + 1) preserving B = B1 + B2 exactly and merging two cycles
-- of A and two cycles of C, proved unconditionally transitive.
-- 4. Terminal 2-way split into H1 (r3 = 0 residual) and H2 (r3 = 1 residual).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

open Multiset (card_add card_cons card_eq_one card_eq_zero card_erase_of_mem card_pos card_replicate card_singleton coe_add coe_card coe_eq_coe cons_add cons_erase cons_swap count_add count_cons count_cons_self count_eq_zero count_erase_of_ne count_filter count_pos count_replicate count_replicate_self count_sub exists_cons_of_mem exists_mem_of_ne_zero filter_cons_of_pos gcd_dvd induction_on insert_eq_cons inter_le_right le_iff_count le_sum_of_mem map_add mem_add mem_coe mem_cons mem_cons_of_mem mem_cons_self mem_erase_of_ne mem_of_le mem_of_mem_erase mem_replicate mem_singleton pair_comm replicate_add replicate_succ replicate_zero singleton_add singleton_inj singleton_le sub_le_self sum_add sum_cons sum_replicate)
open List (append_assoc filter_cons length_cons map_append map_congr_left map_cons map_map mem_append_left mem_append_right mem_map pairwise_cons pairwise_map perm_middle)
open Finset (card_bij card_image_of_injective card_product card_univ mem_filter mem_image mem_insert mem_union mem_univ)
open Subgroup (closure_induction closure_le subset_closure zpow_mem)
open Nat (le_of_dvd mul_le_mul_left not_odd_iff_even)
open Set (mem_insert_iff mem_singleton_iff)
open Bool (false_eq_true)
open Perm (mul_apply)

private noncomputable def _w {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
  Finset α := by
 classical
 exact Finset.univ.filter (fun x=>p.SameCycle a x)
private noncomputable def oL {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α):ℕ :=
 (_w p a).card
private lemma _k {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a x : α}:x ∈ _w p a↔p.SameCycle a x:=by
 classical
 simp [_w]
private lemma _b0 {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
  a ∈ _w p a :=
 _k.mpr (SameCycle.refl p a)
private lemma _cf {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a b : α} (h:p.SameCycle a b):_w p a=_w p b:=by
 ext x
 simp only [_k];exact ⟨fun hx=>h.symm.trans hx,fun hx=>h.trans hx⟩
private lemma _bK {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a b : α} (h:¬ p.SameCycle a b):Disjoint (_w p a) (_w p b):=by rw [Finset.disjoint_left];intro x ha hb;exact h ((_k.mp ha).trans (_k.mp hb).symm)
private lemma _au {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a : α} (h:p a=a):_w p a={a}:=by
 ext x
 simp only [_k,Finset.mem_singleton];exact ⟨fun hx=>(hx.eq_of_left h).symm,fun hx=>hx ▸ SameCycle.refl p a⟩
private lemma _aM {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a : α} (h:p a≠ a):_w p a=(p.cycleOf a).support:=by
 classical
 ext x
 rw [_k,mem_support_cycleOf_iff];exact ⟨fun hx=>⟨hx,mem_support.mpr h⟩,fun ⟨hx,_⟩=>hx⟩
private lemma _cT {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α) :
  0< oL p a :=
 Finset.card_pos.mpr ⟨a,_b0 p a⟩
private lemma _s {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α):oL p a=1↔p a=a:=by
 classical
 constructor
 · intro h1
   by_contra hne
   have b:(p.cycleOf a).IsCycle:=isCycle_cycleOf p hne;have h2:2≤(p.cycleOf a).support.card:=b.two_le_card_support;rw [← _aM hne] at h2;change 2≤ oL p a at h2;omega
 · intro h;simp [oL,_au h]
private lemma _an {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a : α} (h:p a≠ a):oL p a=(p.cycleOf a).support.card:=by simp [oL,_aM h]
private lemma _a {α : Type*} [Fintype α] [DecidableEq α] {p:Perm α} {a b : α} (h:p.SameCycle a b):oL p a=oL p b:=by simp [oL,_cf h]
private lemma _ce {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) (a : α):oL p⁻¹ a=oL p a:=by
 have b:_w p⁻¹ a=_w p a:=by
  ext x
  simp only [_k]
  exact ⟨fun ⟨k,hk⟩=>⟨-k,by simpa [zpow_neg] using hk⟩,
   fun ⟨k,hk⟩=>⟨-k,by simpa [zpow_neg] using hk⟩⟩
 simp [oL,b]
private lemma _aQ {d:ℕ} (p:Perm (Fin d)):p.cycleType.sum≤ d:=by rw [sum_cycleType];simpa using Finset.card_le_univ p.support
private lemma _E {α : Type*} (p:Perm α) (x : α):p (p⁻¹ x)=x :=
 p.apply_symm_apply x
private lemma _T {α : Type*} (p:Perm α) (x : α):p⁻¹ (p x)=x :=
 p.symm_apply_apply x
private lemma _a3 {α : Type*} {p:Perm α} {a b : α} {k:ℕ}
  (hk:(p ^ k) a=b):p.SameCycle a b :=
 ⟨(k : ℤ),by simpa [zpow_natCast] using hk⟩
private lemma _a9 {α : Type*} (p:Perm α) (a b : α) :
   p⁻¹.SameCycle a b↔p.SameCycle a b :=
 ⟨fun ⟨k,hk⟩=>⟨-k,by simpa [zpow_neg] using hk⟩,
  fun ⟨k,hk⟩=>⟨-k,by simpa [zpow_neg] using hk⟩⟩
private lemma _j {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b : α} (j:¬ p.SameCycle a b):∀ x : α,(swap a b*p).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 classical
 let q:Perm α := swap a b*p
 have d:∀ u : α,∀ n:ℕ,(∀ k< n,(p ^ k) u≠ p⁻¹ a∧(p ^ k) u≠ p⁻¹ b) →
     (q ^ n) u=(p ^ n) u:=by
   intro u n
   induction n with
   | zero=>intro _;rfl
   | succ n ih =>
     intro hr;have o:(q ^ n) u=(p ^ n) u:=ih (fun k hk=>hr k (Nat.lt_succ_of_lt hk));rw [pow_succ',pow_succ',mul_apply,mul_apply,o]
     have r:p ((p ^ n) u)≠ a:=by intro h;have:=congrArg (fun z=>p⁻¹ z) h;rw [_T p] at this;exact (hr n (Nat.lt_succ_self n)).1 this
     have s:p ((p ^ n) u)≠ b:=by intro h;have:=congrArg (fun z=>p⁻¹ z) h;rw [_T p] at this;exact (hr n (Nat.lt_succ_self n)).2 this
     change swap a b (p ((p ^ n) u))=p ((p ^ n) u);exact swap_apply_of_ne_of_ne r s
 have l:∀ y,p.SameCycle a y→ q.SameCycle a y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have e:∃ n:ℕ,(p ^ n) a=y:=⟨m,hm⟩;let n:=Nat.find e;have hn:(p ^ n) a=y:=Nat.find_spec e
   have hr:∀ k< n,(p ^ k) a≠ p⁻¹ a∧(p ^ k) a≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h
       have h1:(p ^ (k+1)) a=a:=by rw [pow_succ',mul_apply,h,_E p]
       have f:n - (k+1)< n:=by omega
       have h2:(p ^ (n - (k+1))) a=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) a)=(p ^ n) a:=by rw [← mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min e f h2
     · intro h;apply j
       have h1:(p ^ (k+1)) a=b:=by rw [pow_succ',mul_apply,h,_E p]
       exact _a3 h1
   exact _a3 (by rw [d a n hr,hn])
 have g:q.SameCycle a b:=by
   have hp:p.SameCycle a (p⁻¹ a):=⟨-1,by simp⟩
   have h1:q.SameCycle a (p⁻¹ a):=l (p⁻¹ a) hp
   have h2:q (p⁻¹ a)=b:=by change swap a b (p (p⁻¹ a))=b;rw [_E p,swap_apply_left]
   exact h1.trans ⟨1,by simpa using h2⟩
 have t:∀ y,p.SameCycle b y→ q.SameCycle b y:=by
   intro y hy;obtain ⟨m,hm⟩:=hy.exists_nat_pow_eq;have e:∃ n:ℕ,(p ^ n) b=y:=⟨m,hm⟩;let n:=Nat.find e;have hn:(p ^ n) b=y:=Nat.find_spec e
   have hr:∀ k< n,(p ^ k) b≠ p⁻¹ a∧(p ^ k) b≠ p⁻¹ b:=by
     intro k hk;refine ⟨?_,?_⟩
     · intro h;apply j
       have h1:(p ^ (k+1)) b=a:=by rw [pow_succ',mul_apply,h,_E p]
       exact (_a3 h1).symm
     · intro h
       have h1:(p ^ (k+1)) b=b:=by rw [pow_succ',mul_apply,h,_E p]
       have f:n - (k+1)< n:=by omega
       have h2:(p ^ (n - (k+1))) b=y:=by
         have h3:(p ^ (n - (k+1))) ((p ^ (k+1)) b)=(p ^ n) b:=by rw [← mul_apply,← pow_add,Nat.sub_add_cancel (by omega)]
         rw [h1,hn] at h3;exact h3
       exact Nat.find_min e f h2
   exact _a3 (by rw [d b n hr,hn])
 have c:∀ u,(p.SameCycle a u∨p.SameCycle b u) →
     (p.SameCycle a (q u)∨p.SameCycle b (q u)):=by
   intro u hu;change p.SameCycle a (swap a b (p u))∨p.SameCycle b (swap a b (p u))
   by_cases h1:p u=a
   · rw [h1,swap_apply_left];exact Or.inr (SameCycle.refl p b)
   · by_cases h2:p u=b
     · rw [h2,swap_apply_right];exact Or.inl (SameCycle.refl p a)
     · rw [swap_apply_of_ne_of_ne h1 h2];rcases hu with ha|hb
       · exact Or.inl (sameCycle_apply_right.mpr ha)
       · exact Or.inr (sameCycle_apply_right.mpr hb)
 have i:∀ n:ℕ,p.SameCycle a ((q ^ n) a)∨p.SameCycle b ((q ^ n) a):=by
   intro n
   induction n with
   | zero=>exact Or.inl (SameCycle.refl p a)
   | succ n ih=>rw [pow_succ',mul_apply];exact c _ ih
 intro x;constructor
 · intro hx;obtain ⟨n,hn⟩:=hx.exists_nat_pow_eq;rw [← hn];exact i n
 · intro hx;rcases hx with ha|hb
   · exact l x ha
   · exact g.trans (t x hb)
private lemma _F {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b x y : α} (ha:¬ p.SameCycle a x) (hb:¬ p.SameCycle b x):(swap a b*p).SameCycle x y↔p.SameCycle x y:=by
 have d:∀ z,p.SameCycle x z→(swap a b*p) z=p z:=by
   intro z hz;change swap a b (p z)=p z;apply swap_apply_of_ne_of_ne
   · intro h;exact ha (h ▸ sameCycle_apply_right.mpr hz).symm
   · intro h;exact hb (h ▸ sameCycle_apply_right.mpr hz).symm
 have c:∀ k:ℕ,((swap a b*p) ^ k) x=(p ^ k) x:=by
   intro k
   induction k with
   | zero=>rfl
   | succ k ih =>
     rw [pow_succ',pow_succ',mul_apply,mul_apply,ih];exact d _ (_a3 rfl)
 constructor
 · intro hq;obtain ⟨n,hn⟩:=hq.exists_nat_pow_eq;rw [c n] at hn;exact _a3 hn
 · intro hp;obtain ⟨n,hn⟩:=hp.exists_nat_pow_eq
   exact _a3 (by rw [c n,hn])
private lemma _l {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b : α} (d:¬ p.SameCycle a b):∀ x : α,(p*swap a b).SameCycle a x↔p.SameCycle a x∨p.SameCycle b x:=by
 intro x
 have c:p*swap a b=p*(swap a b*p)*p⁻¹ := by group
 rw [c]
 have h1:(p*(swap a b*p)*p⁻¹).SameCycle a x ↔
    (swap a b*p).SameCycle (p⁻¹ a) (p⁻¹ x):=by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩;have:=congrArg (fun z=>p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b*p) ^ k) (p⁻¹ a))=x;rw [hk,_E p]
 rw [h1]
 have e:(swap a b*p).SameCycle a (p⁻¹ a) :=
  (_j p d (p⁻¹ a)).mpr (Or.inl ⟨-1,by simp⟩)
 have h2:(swap a b*p).SameCycle (p⁻¹ a) (p⁻¹ x)↔(swap a b*p).SameCycle a (p⁻¹ x) :=
  ⟨fun h=>e.trans h,fun h=>e.symm.trans h⟩
 rw [h2,_j p d (p⁻¹ x)];simp [sameCycle_symm_apply_right]
private lemma _ak {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b x y : α} (ha:¬ p.SameCycle a x) (hb:¬ p.SameCycle b x):(p*swap a b).SameCycle x y↔p.SameCycle x y:=by
 have c:p*swap a b=p*(swap a b*p)*p⁻¹ := by group
 rw [c]
 have h1:(p*(swap a b*p)*p⁻¹).SameCycle x y ↔
    (swap a b*p).SameCycle (p⁻¹ x) (p⁻¹ y):=by
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩;have:=congrArg (fun z=>p⁻¹ z) hk;rw [conj_zpow] at this;simpa using this
  · rintro ⟨k,hk⟩
    refine ⟨k,?_⟩;rw [conj_zpow];change p (((swap a b*p) ^ k) (p⁻¹ x))=y;rw [hk,_E p]
 rw [h1];have d:¬ p.SameCycle a (p⁻¹ x):=fun h=>ha (sameCycle_symm_apply_right.mp h);have e:¬ p.SameCycle b (p⁻¹ x):=fun h=>hb (sameCycle_symm_apply_right.mp h);rw [_F p d e]
 exact ⟨fun h=>by
    have:=sameCycle_apply_left.mpr (sameCycle_apply_right.mpr h)
    simpa using this,
  fun h=>sameCycle_symm_apply_left.mpr (sameCycle_symm_apply_right.mpr h)⟩
private lemma _ah {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b : α} (d:¬ p.SameCycle a b):oL (swap a b*p) a=oL p a+oL p b:=by
 have c:_w (swap a b*p) a=_w p a ∪ _w p b:=by
  ext x
  simp only [_k,mem_union];exact _j p d x
 simp only [oL,c,Finset.card_union_of_disjoint (_bK d)]
private lemma _N {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b : α} (d:¬ p.SameCycle a b):oL (p*swap a b) a=oL p a+oL p b:=by
 have c:_w (p*swap a b) a=_w p a ∪ _w p b:=by
  ext x
  simp only [_k,mem_union];exact _l p d x
 simp only [oL,c,Finset.card_union_of_disjoint (_bK d)]
private lemma _a1 {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b x : α} (ha:¬ p.SameCycle a x) (hb:¬ p.SameCycle b x):oL (swap a b*p) x=oL p x:=by
 have c:_w (swap a b*p) x=_w p x:=by
  ext y
  simp only [_k];exact _F p ha hb
 simp [oL,c]
private lemma _U {α : Type*} [Fintype α] [DecidableEq α] (p:Perm α) {a b x : α} (ha:¬ p.SameCycle a x) (hb:¬ p.SameCycle b x):oL (p*swap a b) x=oL p x:=by
 have c:_w (p*swap a b) x=_w p x:=by
  ext y
  simp only [_k];exact _ak p ha hb
 simp [oL,c]
private def _f {m:ℕ} (p:Perm (Fin m)):Perm (Fin (m+1)) where
 toFun:=Fin.cases 0 (fun i=>(p i).succ)
 invFun:=Fin.cases 0 (fun i=>(p⁻¹ i).succ)
 left_inv:=Fin.cases rfl (fun i=>by simp)
 right_inv:=Fin.cases rfl (fun i=>by simp)
private lemma _x {m:ℕ} (p:Perm (Fin m)):_f p 0=0:=rfl
private lemma _p {m:ℕ} (p:Perm (Fin m)) (i:Fin m) :
   _f p i.succ=(p i).succ:=rfl
private lemma _d2 {m:ℕ} (p:Perm (Fin m)):(_f p)⁻¹ = _f p⁻¹ := rfl
private lemma _cF {m:ℕ}:_f (1:Perm (Fin m))=1:=by ext x;exact Fin.cases rfl (fun _=>rfl) x
private lemma _bz {m:ℕ} (p q:Perm (Fin m)):_f (p*q)=_f p*_f q:=by ext x;exact Fin.cases rfl (fun _=>rfl) x
private lemma _cZ {m:ℕ} (p:Perm (Fin m)) (k:ℕ):_f (p ^ k)=(_f p) ^ k:=by
 induction k with
 | zero=>exact _cF
 | succ k ih=>rw [pow_succ,pow_succ,_bz,ih]
private lemma _g {m:ℕ} (p:Perm (Fin m)) (i j:Fin m):(_f p).SameCycle i.succ j.succ↔p.SameCycle i j:=by
 constructor
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq;rw [← _cZ,_p] at hk;exact _a3 (Fin.succ_injective _ hk)
 · intro h;obtain ⟨k,hk⟩:=h.exists_nat_pow_eq
   exact _a3 (by rw [← _cZ,_p,hk])
private lemma _b {m:ℕ} (p:Perm (Fin m)) (i:Fin m):¬ (_f p).SameCycle i.succ 0:=by intro h;have:=h.symm.eq_of_left (_x p);exact Fin.succ_ne_zero i this.symm
private lemma _bN {m:ℕ} (p:Perm (Fin m)) (a b:Fin m):(_f p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have d:(_f p)⁻¹ = _f p⁻¹ := by
   apply Equiv.ext;intro v
   refine Fin.cases ?_ (fun i => ?_) v
   · rw [Perm.inv_eq_iff_eq];simp [_x]
   · rw [Perm.inv_eq_iff_eq];simp [_p]
 have c:∀ n : ℤ,(_f p ^ n) a.succ=((p ^ n) a).succ:=by
   intro n
   induction n using Int.induction_on with
   | zero=>simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,mul_apply,ih,
      _p,zpow_add,zpow_one,mul_apply]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,mul_apply,ih,
      d,_p,zpow_add,zpow_neg_one,mul_apply]
 constructor
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [c] at hk;exact Fin.succ_injective _ hk
 · rintro ⟨k,hk⟩;refine ⟨k,?_⟩;rw [c,hk]
private lemma _C {m:ℕ} (p:Perm (Fin m)):oL (_f p) 0=1 :=
 (_s (_f p) 0).mpr (_x p)
private lemma _m {m:ℕ} (p:Perm (Fin m)) (i:Fin m):oL (_f p) i.succ=oL p i:=by
 have a:_w (_f p) i.succ=(_w p i).image Fin.succ:=by
  ext x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp [_k,_b]
  · simp only [_k,mem_image,_g,Fin.succ_inj];exact ⟨fun h=>⟨j,h,rfl⟩,fun ⟨k,hk,hkj⟩=>hkj ▸ hk⟩
 simp only [oL,a,card_image_of_injective _ (Fin.succ_injective m)]
private lemma _cQ {m:ℕ} (p:Perm (Fin m)):(_f p).cycleType=p.cycleType:=by
 let f:Fin m ≃ {x:Fin (m+1) // x≠0} :=
  { toFun:=fun i=>⟨i.succ,Fin.succ_ne_zero i⟩
    invFun:=fun x=>x.1.pred x.2
    left_inv:=fun i=>Fin.pred_succ i
    right_inv:=fun x=>Subtype.ext (Fin.succ_pred x.1 x.2) }
 have h:_f p=p.extendDomain f:=by
  apply Equiv.ext;intro x
  refine Fin.cases ?_ (fun i => ?_) x
  · rw [_x]
    symm
    exact Equiv.Perm.extendDomain_apply_not_subtype p f (b:=(0:Fin (m+1))) (by simp)
  · rw [_p]
    symm
    exact Equiv.Perm.extendDomain_apply_image p f i
 rw [h,Equiv.Perm.cycleType_extendDomain f]
private lemma _o {m:ℕ} (p:Perm (Fin m)) (u a b:Fin m):(_f p*swap u.succ (0:Fin (m+1))).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 let t:Perm (Fin (m+1)):=swap u.succ 0;let q:Perm (Fin (m+1)):=_f p*t
 have s:q 0=(p u).succ:=by simp [q,t,_p]
 have w:q u.succ=0:=by simp [q,t,_x]
 have f:∀ i:Fin m,i≠ u→ q i.succ=(p i).succ:=by intro i hi;have x:i.succ≠ u.succ:=fun h=>hi (Fin.succ_injective _ h);simp [q,t,swap_apply_of_ne_of_ne x (Fin.succ_ne_zero i),_p]
 have e:∀ i:Fin m,q.SameCycle i.succ (p i).succ:=by
   intro i
   by_cases hi:i=u
   · rw [hi];refine ⟨(2:ℕ),?_⟩;rw [zpow_natCast,sq,mul_apply,w,s]
   · exact ⟨1,by simp [f i hi]⟩
 constructor
 · intro h
   by_contra x
   have y:∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q v=0→ p.SameCycle a u)∧(∀ j:Fin m,q v=j.succ→ p.SameCycle a j):=by
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;have a1:p.SameCycle a u:=h0 rfl;rw [s]
       exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
         fun j hj=>by rw [← Fin.succ_injective _ hj];exact a1.trans ⟨1,rfl⟩⟩
     · intro _ hs;have l:p.SameCycle a i:=hs i rfl
       by_cases hi:i=u
       · rw [hi,w];exact ⟨fun _=>hi ▸ l,fun j hj=>absurd hj.symm (Fin.succ_ne_zero j)⟩
       · rw [f i hi]
         exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
          fun j hj=>by rw [← Fin.succ_injective _ hj];exact l.trans ⟨1,rfl⟩⟩
   have c:∀ v:Fin (m+1),
       (v=0→ p.SameCycle a u) →
       (∀ i:Fin m,v=i.succ→ p.SameCycle a i) →
       (q⁻¹ v=0→ p.SameCycle a u)∧(∀ j:Fin m,q⁻¹ v=j.succ→ p.SameCycle a j):=by
     have g:q⁻¹ 0=u.succ:=by rw [Perm.inv_eq_iff_eq];exact w.symm
     have d:q⁻¹ (p u).succ=0:=by rw [Perm.inv_eq_iff_eq];exact s.symm
     intro v
     refine Fin.cases ?_ (fun i => ?_) v
     · intro h0 _;rw [g]
       exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
         fun j hj=>by rw [← Fin.succ_injective _ hj];exact h0 rfl⟩
     · intro _ hs;have l:p.SameCycle a i:=hs i rfl
       by_cases hi:i=p u
       · subst hi;rw [d]
         exact ⟨fun _=>l.trans ⟨-1,by simp⟩,fun j hj=>absurd hj.symm (Fin.succ_ne_zero j)⟩
       · have z:p⁻¹ i≠ u:=fun heq=>hi (by rw [← heq];simp)
         have o:q⁻¹ i.succ=(p⁻¹ i).succ:=by rw [Perm.inv_eq_iff_eq];rw [f (p⁻¹ i) z];simp
         rw [o]
         exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
          fun j hj=>by rw [← Fin.succ_injective _ hj];exact l.trans ⟨-1,rfl⟩⟩
   rcases h with ⟨k,hk⟩
   have r:∀ n : ℤ,
       ((q ^ n) a.succ=0→ p.SameCycle a u) ∧
       (∀ j:Fin m,(q ^ n) a.succ=j.succ→ p.SameCycle a j):=by
     intro n
     induction n using Int.induction_on with
     | zero =>
       simp only [zpow_zero,Perm.coe_one,id_eq]
       exact ⟨fun h0'=>absurd h0' (Fin.succ_ne_zero _),
         fun j hj=>by rw [Fin.succ_injective _ hj]⟩
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,mul_apply]
       exact y _ ih.1 ih.2
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,mul_apply]
       exact c _ ih.1 ih.2
   exact x ((r k).2 b hk)
 · rintro ⟨k,hk⟩
   have a0:∀ n : ℤ,q.SameCycle a.succ ((p ^ n) a).succ:=by
     intro n
     induction n using Int.induction_on with
     | zero=>simpa using SameCycle.refl q a.succ
     | succ n ih =>
       rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,mul_apply]
       exact ih.trans (e ((p ^ (n : ℤ)) a))
     | pred n ih =>
       rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,mul_apply]
       have hs:=e (p⁻¹ ((p ^ (-(n : ℤ))) a));rw [_E] at hs;exact ih.trans hs.symm
   have:=a0 k
   rwa [hk] at this
private lemma _K {m:ℕ} (p:Perm (Fin m)) (u a b:Fin m):(swap u.succ (0:Fin (m+1))*_f p).SameCycle a.succ b.succ↔p.SameCycle a b:=by
 have c:(swap u.succ (0:Fin (m+1))*_f p)⁻¹ = _f p⁻¹ * swap u.succ 0:=by
  rw [mul_inv_rev,swap_inv]
  congr 1
 rw [← _a9,c,_o,_a9]
private def _i {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)):Perm (Fin (d₁ + d₂)) :=
 finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p₁ p₂)
private lemma _av {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (i:Fin d₁):_i p₁ p₂ (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl (p₁ i)):=by simp [_i]
private lemma _aq {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (j:Fin d₂):_i p₁ p₂ (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr (p₂ j)):=by simp [_i]
private lemma _bF {d₁ d₂:ℕ}:_i (1:Perm (Fin d₁)) (1:Perm (Fin d₂))=1:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_i]
private lemma _bn {d₁ d₂:ℕ} (p₁ q₁:Perm (Fin d₁)) (p₂ q₂:Perm (Fin d₂)):_i (p₁*q₁) (p₂*q₂)=_i p₁ p₂*_i q₁ q₂:=by
 apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
 cases s <;> simp [_i]
private lemma _bm {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) :
  (_i p₁ p₂)⁻¹ = _i p₁⁻¹ p₂⁻¹ :=
 (eq_inv_of_mul_eq_one_right (by rw [← _bn,mul_inv_cancel,mul_inv_cancel,_bF])).symm
private lemma _by {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (k : ℤ) (i:Fin d₁):(_i p₁ p₂ ^ k) (finSumFinEquiv (Sum.inl i))=finSumFinEquiv (Sum.inl ((p₁ ^ k) i)):=by
 induction k using Int.induction_on generalizing i with
 | zero=>simp
 | succ n ih =>
  rw [zpow_add,zpow_one,mul_apply,_av,ih,zpow_add,zpow_one,mul_apply]
 | pred n ih =>
  rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,mul_apply,
   _bm,_av,ih,zpow_add,zpow_neg_one,mul_apply]
private lemma _c9 {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (k : ℤ) (j:Fin d₂):(_i p₁ p₂ ^ k) (finSumFinEquiv (Sum.inr j))=finSumFinEquiv (Sum.inr ((p₂ ^ k) j)):=by
 induction k using Int.induction_on generalizing j with
 | zero=>simp
 | succ n ih =>
  rw [zpow_add,zpow_one,mul_apply,_aq,ih,zpow_add,zpow_one,mul_apply]
 | pred n ih =>
  rw [show -(n : ℤ) - 1 = -(n : ℤ)+(-1) by ring,zpow_add,zpow_neg_one,mul_apply,
   _bm,_aq,ih,zpow_add,zpow_neg_one,mul_apply]
private lemma _aj {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (a b:Fin d₁):(_i p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inl b))↔p₁.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_by] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inl.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_by p₁ p₂ k a⟩
private lemma _aw {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (a b:Fin d₂):(_i p₁ p₂).SameCycle (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b))↔p₂.SameCycle a b:=by
 constructor
 · rintro ⟨k,hk⟩
   rw [_c9] at hk;have:=finSumFinEquiv.injective hk;exact ⟨k,Sum.inr.inj this⟩
 · rintro ⟨k,rfl⟩
   exact ⟨k,_c9 p₁ p₂ k a⟩
private lemma _q {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (a:Fin d₁) (b:Fin d₂):¬ (_i p₁ p₂).SameCycle (finSumFinEquiv (Sum.inl a)) (finSumFinEquiv (Sum.inr b)):=by
 rintro ⟨k,hk⟩
 rw [_by] at hk;have:=finSumFinEquiv.injective hk;exact Sum.inl_ne_inr this
private lemma _a7 {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (a:Fin d₁):oL (_i p₁ p₂) (finSumFinEquiv (Sum.inl a))=oL p₁ a:=by
 classical
 have h:_w (_i p₁ p₂) (finSumFinEquiv (Sum.inl a)) =
   (_w p₁ a).image (fun i=>finSumFinEquiv (Sum.inl i)):=by
  ext x
  obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
  cases s with
  | inl i =>
   simp only [_k,mem_image,_aj];constructor
   · intro hi;exact ⟨i,hi,rfl⟩
   · rintro ⟨j,hj,hjeq⟩
     have:=Sum.inl.inj (finSumFinEquiv.injective hjeq);exact this ▸ hj
  | inr j =>
   simp only [_k,mem_image];constructor
   · intro b;exact absurd b (_q p₁ p₂ a j)
   · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inl_ne_inr
 rw [oL,oL,h,card_image_of_injective];intro i j c;exact Sum.inl.inj (finSumFinEquiv.injective c)
private lemma _ad {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)) (b:Fin d₂):oL (_i p₁ p₂) (finSumFinEquiv (Sum.inr b))=oL p₂ b:=by
 classical
 have h:_w (_i p₁ p₂) (finSumFinEquiv (Sum.inr b)) =
   (_w p₂ b).image (fun j=>finSumFinEquiv (Sum.inr j)):=by
  ext x
  obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
  cases s with
  | inl i =>
   simp only [_k,mem_image];constructor
   · intro a;exact absurd a.symm (_q p₁ p₂ i b)
   · rintro ⟨_,_,heq⟩;exact absurd (finSumFinEquiv.injective heq) Sum.inr_ne_inl
  | inr j =>
   simp only [_k,mem_image,_aw];constructor
   · intro hj;exact ⟨j,hj,rfl⟩
   · rintro ⟨k,hk,hkeq⟩
     have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
 rw [oL,oL,h,card_image_of_injective];intro i j c;exact Sum.inr.inj (finSumFinEquiv.injective c)
private lemma _bo {α β : Type*} [DecidableEq β] (s:Multiset α) (f : α → β) (k : β):(s.map f).count k=(s.filter (fun a=>f a=k)).card:=by
 induction s using induction_on with
 | empty=>simp
 | cons a t ih =>
  by_cases h:f a=k
  · simp [h,ih]
  · simp [h,Ne.symm h,ih]
private lemma _c7 {s:Multiset ℕ} {g:ℕ} (_hg:0< g) (b:∀ x ∈ s,g ∣ x):(s.map (· / g)).map (g * ·)=s∧(s.map (· / g)).sum*g=s.sum:=by
 induction s using induction_on with
 | empty=>simp
 | cons a t ih =>
  have ha:g ∣ a:=b a (mem_cons_self _ _);have ht:=ih (fun x hx=>b x (mem_cons_of_mem hx));refine ⟨?_,?_⟩
  · simp only [Multiset.map_cons,ht.1,Nat.mul_div_cancel' ha]
  · simp only [Multiset.map_cons,sum_cons,Nat.add_mul,ht.2,Nat.div_mul_cancel ha]
private lemma _aH {s:Multiset ℕ} (hs:s≠0):∃ x ∈ s,∀ y ∈ s,x≤ y:=by
 induction s using induction_on with
 | empty=>exact absurd rfl hs
 | cons a t ih =>
  by_cases ht:t=0
  · subst ht;exact ⟨a,by simp,fun y hy=>by simp at hy;omega⟩
  · rcases ih ht with ⟨m,hm,b⟩
    by_cases d:a≤ m
    · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl|c
      · exact le_rfl
      · exact le_trans d (b y c)
    · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl|c
      · omega
      · exact b y c
private lemma _bc {s:Multiset ℕ} (hs:s≠0):∃ x ∈ s,∀ y ∈ s,y≤ x:=by
 induction s using induction_on with
 | empty=>exact absurd rfl hs
 | cons a t ih =>
  by_cases ht:t=0
  · subst ht;exact ⟨a,by simp,fun y hy=>by simp at hy;omega⟩
  · rcases ih ht with ⟨m,hm,b⟩
    by_cases d:m≤ a
    · refine ⟨a,mem_cons_self _ _,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl|c
      · exact le_rfl
      · exact le_trans (b y c) d
    · refine ⟨m,mem_cons_of_mem hm,fun y hy => ?_⟩;rcases mem_cons.mp hy with rfl|c
      · omega
      · exact b y c
private lemma _e {s:Multiset ℕ} {m:ℕ} (h:∀ x ∈ s,m≤ x):s.card*m≤ s.sum:=by
 induction s using induction_on with
 | empty=>simp
 | cons a t ih =>
  have ha:=h a (mem_cons_self _ _);have ht:=ih (fun x hx=>h x (mem_cons_of_mem hx));simp only [card_cons,sum_cons,Nat.add_mul,one_mul];omega
private lemma _ao {s:Multiset ℕ} (hs:s≠0) (a:∀ x ∈ s,0< x):0< s.gcd:=by
 rcases exists_mem_of_ne_zero hs with ⟨x,hx⟩
 by_contra h0
 have b:s.gcd=0:=by omega
 have c:x=0:=by have:=gcd_dvd hx;rw [b] at this;exact zero_dvd_iff.mp this
 exact (a x hx).ne' c
private lemma _aP {d:ℕ} {b c:Multiset ℕ} {x:ℕ} (hb2:2≤ b.card) (hc2:2≤ c.card) (e:b.sum=d) (g:c.sum=d) (hle:b.card+c.card - 1≤ d) (i:∀ y ∈ b,x≤ y) (j:∀ y ∈ c,x≤ y):x≤ d+2 - (b.card+c.card):=by
 have h1:b.card*x≤ d:=e ▸ _e i;have h2:c.card*x≤ d:=g ▸ _e j
 have h3:(b.card+c.card)*x≤2*d:=by rw [Nat.add_mul];omega
 set u:=b.card+c.card;set f:=d+2 - u
 have k:4≤ u:=by omega
 have l:1≤ f:=by omega
 have h:d=u+f - 2:=by omega
 by_contra hgt
 have m:f+1≤ x:=by omega
 have hmul:u*(f+1)≤ u*x:=mul_le_mul_left u m
 have a:u*(f+1)+4≤2*u+2*f:=by omega
 zify at k l a
 nlinarith
private lemma _M {s:Multiset ℕ} (h1:1 ∈ s):s.gcd=1 :=
 Nat.eq_one_of_dvd_one (gcd_dvd h1)
private lemma _y {s:Multiset ℕ} {a:ℕ} (h:a ∈ s):s≠0:=by rintro rfl;simp at h
private lemma _D (s:Multiset ℕ) (a:ℕ):s+{a}=a::ₘs:=by rw [add_comm];rfl
private lemma _P (a b:ℕ) (s:Multiset ℕ):(a::ₘs)+{b}=(b::ₘs)+{a}:=by rw [_D,_D,cons_swap]
private lemma _cP {s:Multiset ℕ} {a b:ℕ} (ha:a ∈ s) (hb:b ∈ s.erase a):a ∈ s.erase b:=by
 by_cases c:a=b
 · subst c;exact hb
 · exact (mem_erase_of_ne c).mpr ha
private lemma _a4 {g x:ℕ} (hx:0< x) (hdvd:g ∣ x):g≤ x :=
 le_of_dvd hx hdvd
private lemma _r {m:Multiset ℕ} {v k:ℕ} (hk:k≤ m.count v):∃ r:Multiset ℕ,m=Multiset.replicate k v+r:=by
 induction k generalizing m with
 | zero=>exact ⟨m,by simp⟩
 | succ k ih =>
  have a:v ∈ m:=count_pos.mp (by omega)
  have b:k≤(m.erase v).count v:=by rw [Multiset.count_erase_self];omega
  rcases ih b with ⟨r,hr⟩;refine ⟨r,?_⟩;rw [replicate_succ,cons_add,← hr,cons_erase a]
private lemma _am {m:Multiset ℕ} (h2:2 ∈ m) {u:ℕ} (hu:u ∈ m) (a:Odd u):m.gcd=1:=by
 have b:m.gcd ∣ 2:=gcd_dvd h2;have d:m.gcd ∣ u:=gcd_dvd hu
 have hle2:m.gcd≤2:=le_of_dvd (by decide) b
 have hne0:m.gcd≠0:=by intro h0;rw [h0] at b;exact absurd (zero_dvd_iff.mp b) (by decide)
 have hne2:m.gcd≠2:=by intro c;rw [c] at d;rcases a with ⟨t,rfl⟩;rcases d with ⟨r,hr⟩;omega
 omega
private lemma _a0 {α : Type*} (a : α) (l:List α) :
   ((a :: l:List α):Multiset α)=a::ₘ(l:Multiset α):=rfl
private lemma _bD (M:Multiset ℕ):M.sum % 2=(M.filter Odd).card % 2:=by
 induction M using induction_on with
 | empty=>simp
 | cons a t ih =>
  simp only [sum_cons,Multiset.filter_cons]
  by_cases ha:Odd a
  · simp only [ha,ite_true,card_add,card_singleton];rcases ha with ⟨k,rfl⟩;omega
  · simp only [ha,ite_false,zero_add]
    have hev:a % 2=0:=by
     rcases Nat.even_or_odd a with ⟨k,hk⟩|ho
     · omega
     · exact absurd ho ha
    omega
private lemma _h {m:Multiset ℕ} {k:ℕ}
  (h:∀ x ∈ m,x=k):m=Multiset.replicate m.card k :=
 Multiset.eq_replicate_card.mpr h
private lemma _cp {m:Multiset ℕ} (a:∀ x ∈ m,0< x) (b:∀ x ∈ m,x≤3):m.card=m.count 1+m.count 2+m.count 3∧m.sum=m.count 1+2*m.count 2+3*m.count 3:=by
 induction m using induction_on with
 | empty=>simp
 | cons x s ih =>
  have d:0< x:=a x (mem_cons_self _ _);have hxle:x≤3:=b x (mem_cons_self _ _)
  have ⟨hcard,hsum⟩:=ih (fun y hy=>a y (mem_cons_of_mem hy))
   (fun y hy=>b y (mem_cons_of_mem hy))
  have c:x=1∨x=2∨x=3:=by omega
  rcases c with rfl|rfl|rfl <;>
   simp <;> omega
private lemma _aE {m:Multiset ℕ} (b:∀ x ∈ m,0< x) (a:∀ x ∈ m,x≤2):m.card=m.count 1+m.count 2∧m.sum=m.count 1+2*m.count 2:=by
 have ⟨hc,hs⟩:=_cp b (fun x hx=>le_trans (a x hx) (by omega))
 have hc3:m.count 3=0:=count_eq_zero.mpr (fun h=>by have:=a 3 h;omega)
 omega
private lemma _bv {m:Multiset ℕ} (a:∀ x ∈ m,2≤ x) (b:∀ x ∈ m,x≤4):m.card=m.count 2+m.count 3+m.count 4∧m.sum=2*m.count 2+3*m.count 3+4*m.count 4:=by
 induction m using induction_on with
 | empty=>simp
 | cons x s ih =>
  have hxge:2≤ x:=a x (mem_cons_self _ _);have hxle:x≤4:=b x (mem_cons_self _ _)
  have ⟨hcard,hsum⟩:=ih (fun y hy=>a y (mem_cons_of_mem hy))
   (fun y hy=>b y (mem_cons_of_mem hy))
  have c:x=2∨x=3∨x=4:=by omega
  rcases c with rfl|rfl|rfl <;>
   simp <;> omega
private lemma _cd {L:List ℕ} {a:ℕ} (h:∀ x ∈ L,a≤ x):L.length*a≤ L.sum:=by
 induction L with
 | nil=>simp
 | cons x t ih =>
  have hx:=h x List.mem_cons_self;have ht:=ih (fun y hy=>h y (List.mem_cons_of_mem x hy));simp [Nat.succ_mul];omega
private lemma _c3 {A B C:List ℕ} (h1:List.Forall₂ (· ≤ ·) A B) (h2:List.Forall₂ (· ≤ ·) B C):List.Forall₂ (· ≤ ·) A C:=by
 induction h1 generalizing C with
 | nil=>cases h2;exact List.Forall₂.nil
 | cons hab _ ih =>
  cases h2 with
  | cons hbc h2p=>exact List.Forall₂.cons (le_trans hab hbc) (ih h2p)
private lemma _ck {m:Multiset ℕ} (b:∀ x ∈ m,0< x) (c:∀ x ∈ m,x≤3):m=Multiset.replicate (m.count 1) 1+Multiset.replicate (m.count 2) 2 + Multiset.replicate (m.count 3) 3:=by
 ext x
 simp only [count_add,count_replicate]
 by_cases h1:x=1
 · subst h1;simp
 · by_cases h2:x=2
   · subst h2;simp
   · by_cases h3:x=3
     · subst h3;simp
     · simp only [Ne.symm h1,Ne.symm h2,Ne.symm h3,↓reduceIte,add_zero];rw [count_eq_zero];intro a;have:=b x a;have:=c x a;omega
private lemma _aV {d:ℕ} (p q:Perm (Fin d)):fullCycleType (q*p*q⁻¹)=fullCycleType p:=by simp [fullCycleType]
private lemma _z {d:ℕ} (p:Perm (Fin d)):fullCycleType p⁻¹ = fullCycleType p:=by simp [fullCycleType]
private lemma _aZ {d d':ℕ} (h:d=d') {a b c:Multiset ℕ} (hr:∃ x y z:Perm (Fin d), fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c∧x*y*z=1∧Transitive x y z):∃ x y z:Perm (Fin d'), fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c∧x*y*z=1∧Transitive x y z:=by subst h;exact hr
private lemma _B {d:ℕ} {x y z:Perm (Fin d)} (a:x*y*z=1):Transitive x y z↔∀ i j:Fin d,∃ g ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),g i=j:=by
 have b:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
    Subgroup.closure ({y,z}:Set (Perm (Fin d))):=by
  apply le_antisymm
  · rw [closure_le];intro u hu;simp only [mem_insert_iff,mem_singleton_iff] at hu;rcases hu with rfl|rfl|rfl
    · have hx:u=(y*z)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [mul_assoc] using a)
      rw [hx]
      exact Subgroup.inv_mem _ (Subgroup.mul_mem _
       (subset_closure (by simp)) (subset_closure (by simp)))
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
  · exact Subgroup.closure_mono (by intro u hu;rcases hu with rfl|rfl <;> simp)
 change (∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),g i=j)↔_;rw [b]
private lemma _aO {d:ℕ} {x y z:Perm (Fin d)} (a:x*y*z=1):Transitive x y z↔∀ i j:Fin d,∃ g ∈ Subgroup.closure ({x,y}:Set (Perm (Fin d))),g i=j:=by
 have b:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) =
    Subgroup.closure ({x,y}:Set (Perm (Fin d))):=by
  apply le_antisymm
  · rw [closure_le];intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg;rcases hg with hg|hg|hg
    · rw [hg];exact subset_closure (by simp)
    · rw [hg];exact subset_closure (by simp)
    · rw [hg];have hz:z=(x*y)⁻¹ := eq_inv_of_mul_eq_one_right a;rw [hz]
      exact Subgroup.inv_mem _ (Subgroup.mul_mem _
       (subset_closure (by simp)) (subset_closure (by simp)))
  · exact Subgroup.closure_mono (by
      intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg ⊢;tauto)
 simp only [OMA.S_aist_zieve_conjecture_three_branch_points.Transitive,b]
private lemma _aA {d:ℕ} {a b c:Multiset ℕ} (h:∃ x y z:Perm (Fin d), fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c∧x*y*z=1∧Transitive x y z):∃ x y z:Perm (Fin d), fullCycleType x=a∧fullCycleType y=c∧fullCycleType z=b∧x*y*z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,hx,hy,hz,f,k⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,by rw [_z,hx],by rw [_z,hz],
   by rw [_z,hy],?_,?_⟩
 · have h1:y*z=x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using f)
   have h2:z⁻¹ * y⁻¹ = x:=by have:=congrArg Inv.inv h1;simpa [mul_inv_rev] using this
   rw [mul_assoc,h2,inv_mul_cancel]
 · intro i j;rcases k i j with ⟨g,hg,l⟩;refine ⟨g,?_,l⟩
   have e:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
      Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
    rw [closure_le];intro u hu;simp only [mem_insert_iff,mem_singleton_iff] at hu;rcases hu with rfl|rfl|rfl
    · simpa using Subgroup.inv_mem _
       (subset_closure (by simp:u⁻¹ ∈ ({u⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
    · simpa using Subgroup.inv_mem _
       (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,z⁻¹,u⁻¹}:Set (Perm (Fin d)))))
    · simpa using Subgroup.inv_mem _
       (subset_closure (by simp:u⁻¹ ∈ ({x⁻¹,u⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   exact e hg
private lemma _R {d:ℕ} (p:Perm (Fin d)) {a b:Fin d} (o:¬ p.SameCycle a b):fullCycleType (swap a b*p)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 classical
 let q:=swap a b*p;have ae:a≠ b:=fun h=>o (h ▸ SameCycle.refl p a);let ca:=p.cycleOf a;let cb:=p.cycleOf b;let qa:=q.cycleOf a;let r:=p*ca⁻¹ * cb⁻¹
 have s:∀ x,p.SameCycle a x→ ca⁻¹ x=p⁻¹ x:=by intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle a (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_E p]
 have c:∀ x,¬ p.SameCycle a x→ ca⁻¹ x=x:=by intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have t:∀ x,p.SameCycle b x→ cb⁻¹ x=p⁻¹ x:=by intro x hx;rw [inv_eq_iff_eq];have h1:p.SameCycle b (p⁻¹ x):=sameCycle_symm_apply_right.mpr hx;rw [h1.cycleOf_apply,_E p]
 have e:∀ x,¬ p.SameCycle b x→ cb⁻¹ x=x:=by intro x hx;rw [inv_eq_iff_eq];exact (cycleOf_apply_of_not_sameCycle hx).symm
 have f:ca.Disjoint cb:=by
  intro x
  by_cases hx:p.SameCycle a x
  · right;exact cycleOf_apply_of_not_sameCycle (fun h=>o (hx.trans h.symm))
  · left;exact cycleOf_apply_of_not_sameCycle hx
 have a0:∀ x,p.SameCycle a x→ r x=x:=by intro x hx;have af:¬ p.SameCycle b x:=fun h=>o (hx.trans h.symm);change p (ca⁻¹ (cb⁻¹ x))=x;rw [e x af,s x hx,_E p]
 have a1:∀ x,p.SameCycle b x→ r x=x:=by intro x hx;have ag:¬ p.SameCycle a x:=fun h=>o (h.trans hx.symm);have a7:¬ p.SameCycle a (p⁻¹ x):=fun h=>ag (sameCycle_symm_apply_right.mp h);change p (ca⁻¹ (cb⁻¹ x))=x;rw [t x hx,c (p⁻¹ x) a7,_E p]
 have g:r.Disjoint ca:=by
  intro x
  by_cases hx:p.SameCycle a x
  · exact Or.inl (a0 x hx)
  · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have i:r.Disjoint cb:=by
  intro x
  by_cases hx:p.SameCycle b x
  · exact Or.inl (a1 x hx)
  · exact Or.inr (cycleOf_apply_of_not_sameCycle hx)
 have a3:p=ca*cb*r:=by
  have h1:ca*cb=cb*ca:=f.commute;have h2:r*ca=ca*r:=g.commute;have h3:r*cb=cb*r:=i.commute;have h4:ca*cb⁻¹ = cb⁻¹ * ca:=f.inv_right.commute
  calc p=p*(ca⁻¹ * ca)*(cb⁻¹ * cb):=by simp
    _=(p*ca⁻¹ * cb⁻¹)*cb*ca:=by
      calc p*(ca⁻¹ * ca)*(cb⁻¹ * cb)
        = p*ca⁻¹ * (ca*cb⁻¹)*cb:=by simp [mul_assoc]
        _=p*ca⁻¹ * (cb⁻¹ * ca)*cb:=by rw [h4]
        _=(p*ca⁻¹ * cb⁻¹)*(ca*cb):=by simp [mul_assoc]
        _=(p*ca⁻¹ * cb⁻¹)*(cb*ca):=by rw [h1]
        _=(p*ca⁻¹ * cb⁻¹)*cb*ca:=by simp [mul_assoc]
    _=r*cb*ca:=rfl
    _=cb*r*ca:=by rw [h3]
    _=cb*(r*ca):=by rw [mul_assoc]
    _=cb*(ca*r):=by rw [h2]
    _=(cb*ca)*r:=by rw [← mul_assoc]
    _=(ca*cb)*r:=by rw [h1]
 have a2:_w q a=_w p a ∪ _w p b:=by
  ext x
  simp only [_k,mem_union];exact _j p o x
 have l:q a≠ a:=by intro h;have a8:q.SameCycle a b:=(_j p o b).mpr (Or.inr (SameCycle.refl p b));exact ae (a8.eq_of_left h)
 have v:qa.IsCycle:=isCycle_cycleOf q l
 have m:qa.support.card=oL p a+oL p b:=by
  rw [← _aM l,a2, Finset.card_union_of_disjoint (_bK o)]
  rfl
 have j:qa.Disjoint r:=by
  intro x
  by_cases hx:p.SameCycle a x∨p.SameCycle b x
  · rcases hx with ha|hb
    · exact Or.inr (a0 x ha)
    · exact Or.inr (a1 x hb)
  · left;exact cycleOf_apply_of_not_sameCycle (fun h=>hx ((_j p o x).mp h))
 have a4:q=qa*r:=by
  apply Equiv.ext;intro x
  by_cases hx:p.SameCycle a x∨p.SameCycle b x
  · have a9:r x=x:=by rcases hx with ha|hb;exact a0 x ha;exact a1 x hb
    have aa:q.SameCycle a x:=(_j p o x).mpr hx;change q x=qa (r x);rw [a9,aa.cycleOf_apply]
  · push Not at hx
    have a9:r x=p x:=by change p (ca⁻¹ (cb⁻¹ x))=p x;rw [e x hx.2,c x hx.1]
    have ah:¬ q.SameCycle a (p x):=fun h=>by
      rcases (_j p o (p x)).mp h with h1|h2
      · exact hx.1 (sameCycle_apply_right.mp h1)
      · exact hx.2 (sameCycle_apply_right.mp h2)
    have a5:qa (p x)=p x:=cycleOf_apply_of_not_sameCycle ah
    have aa:q x=p x:=by
      change swap a b (p x)=p x;apply swap_apply_of_ne_of_ne
      · intro h;exact hx.1 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p a))
      · intro h;exact hx.2 (sameCycle_apply_right.mp (h ▸ SameCycle.refl p b))
    change q x=qa (r x);rw [a9,a5,aa]
 have w:q.cycleType={oL p a+oL p b}+r.cycleType:=by rw [a4,j.cycleType_mul,v.cycleType,m]
 have y:p.cycleType=ca.cycleType+cb.cycleType+r.cycleType:=by have k:(ca*cb).Disjoint r:=g.symm.mul_left i.symm;rw [a3,k.cycleType_mul,f.cycleType_mul]
 have z:∀ u:Fin d,
    (p.cycleOf u).cycleType+(if p u=u then {1} else 0)={oL p u} ∧
    (p.cycleOf u).cycleType.sum+(if p u=u then 1 else 0)=oL p u:=by
  intro u
  by_cases hu:p u=u
  · have h1:p.cycleOf u=1:=(cycleOf_eq_one_iff p).mpr hu;have h2:oL p u=1:=(_s p u).mpr hu;simp [hu,h1,h2]
  · have h1:(p.cycleOf u).IsCycle:=isCycle_cycleOf p hu;have h2:oL p u=(p.cycleOf u).support.card:=_an hu;simp [hu,h1.cycleType,h2]
 have ac:=z a;have ad:=z b;have hqle:=_aQ q;have hple:=_aQ p
 have n:(if p a=a then 1 else 0)+(if p b=b then 1 else 0) +
    (d - q.cycleType.sum)=d - p.cycleType.sum:=by
  have h1:q.cycleType.sum=oL p a+oL p b+r.cycleType.sum:=by rw [w];simp
  have h2:p.cycleType.sum=ca.cycleType.sum+cb.cycleType.sum+r.cycleType.sum:=by rw [y];simp [add_assoc]
  have h3:ca.cycleType.sum+(if p a=a then 1 else 0)=oL p a:=ac.2;have h4:cb.cycleType.sum+(if p b=b then 1 else 0)=oL p b:=ad.2;omega
 have ab:Multiset.replicate (d - p.cycleType.sum) 1 =
    (if p a=a then {1} else 0)+(if p b=b then {1} else 0) +
    Multiset.replicate (d - q.cycleType.sum) 1:=by
  rw [← n,replicate_add,replicate_add]
  congr 1;congr 1
  · split_ifs <;> simp
  · split_ifs <;> simp
 change q.cycleType+Multiset.replicate (d - q.cycleType.sum) 1+{oL p a,oL p b} =
  p.cycleType+Multiset.replicate (d - p.cycleType.sum) 1+{oL p a+oL p b}
 rw [ab,w,y];have a6:({oL p a,oL p b}:Multiset ℕ)={oL p a}+{oL p b}:=rfl;rw [a6,← ac.1,← ad.1];simp only [ca,cb];abel
private lemma _v {d:ℕ} (p:Perm (Fin d)) {a b:Fin d} (c:¬ p.SameCycle a b):fullCycleType (p*swap a b)+{oL p a,oL p b}=fullCycleType p+{oL p a+oL p b}:=by
 have h:p*swap a b=p*(swap a b*p)*p⁻¹ := by group
 rw [h,_aV];exact _R p c
private lemma _A {m:ℕ} {p:Perm (Fin m)} (hp:fullCycleType p={m}) (u:Fin m):oL p u=m:=by
 have hpos:0< m:=Fin.pos u
 by_cases l:m=1
 · subst l;have i:p u=u:=Subsingleton.elim _ _;exact (_s p u).mpr i
 · have h2:2≤ m:=by omega
   have g:p.cycleType={m}:=by
    have h1:∀ k ∈ p.cycleType,2≤ k:=fun k hk=>two_le_of_mem_cycleType hk
    have a:p.cycleType≤ fullCycleType p:=by simp [fullCycleType]
    rw [hp] at a;rcases Multiset.le_singleton.mp a with h0|d
    · exfalso
      have hsum:(fullCycleType p).sum=m:=by rw [hp];simp
      have b:(fullCycleType p).card=1:=by rw [hp];simp
      simp only [fullCycleType,h0,zero_add,Multiset.sum_zero,Nat.sub_zero, card_replicate] at b
      omega
    · exact d
   have c:p.support.card=m:=by rw [← sum_cycleType,g];simp
   have h:p.support=Finset.univ:=Finset.eq_univ_of_card _ (by simpa using c)
   have j:p u≠ u:=mem_support.mp (h ▸ mem_univ u)
   have e:p.IsCycle:=by rw [← Equiv.Perm.card_cycleType_eq_one,g];simp
   have f:_w p u=Finset.univ:=by
    ext x
    simp only [_k,mem_univ,iff_true];exact e.sameCycle j (mem_support.mp (h ▸ mem_univ x))
   simp [oL,f]
private lemma _t {m:ℕ} (p:Perm (Fin m)) (u:Fin m) {k:ℕ} {rest:Multiset ℕ} (h:fullCycleType p=oL p u::ₘk::ₘrest):∃ v:Fin m,¬ p.SameCycle u v∧oL p v=k:=by
 classical
 by_cases a4:k=1
 · subst a4
   have o:(fullCycleType p).count 1=(Finset.univ.filter (fun x:Fin m=>p x=x)).card:=by
     have w:p.cycleType.count 1=0 :=
       count_eq_zero.mpr (fun h1=>by have:=two_le_of_mem_cycleType h1;omega)
     have e:(Finset.univ.filter (fun x:Fin m=>p x=x)).card=m - p.cycleType.sum:=by
       rw [sum_cycleType]
       have l:(Finset.univ.filter (fun x:Fin m=>p x=x))=p.supportᶜ := by ext x;simp [mem_support]
       rw [l,Finset.card_compl,Fintype.card_fin]
     simp [fullCycleType,count_add,w,e]
   by_cases hpu:p u=u
   · have a3:oL p u=1:=(_s p u).mpr hpu
     have n:1< (Finset.univ.filter (fun x:Fin m=>p x=x)).card:=by rw [← o,h,a3];simp
     obtain ⟨v,hv_mem,hvu⟩:=Finset.exists_mem_ne n u;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc=>hvu (hsc.eq_of_left hpu).symm,(_s p v).mpr hv_mem⟩
   · have q:0< (Finset.univ.filter (fun x:Fin m=>p x=x)).card:=by
       rw [← o,h];simp only [count_cons]
       split_ifs <;> omega
     obtain ⟨v,hv_mem⟩:=Finset.card_pos.mp q;simp only [mem_filter,mem_univ,true_and] at hv_mem;refine ⟨v,fun hsc=>hpu (hsc.symm.eq_of_left hv_mem ▸ hv_mem),(_s p v).mpr hv_mem⟩
 · have y:0< k:=by
     have r:k ∈ fullCycleType p:=by rw [h];simp
     simp only [fullCycleType,mem_add,mem_replicate] at r;rcases r with a5|⟨_,rfl⟩
     · have:=two_le_of_mem_cycleType a5;omega
     · omega
   have a1:2≤ k:=by omega
   have b:∀ x,2≤ x→(fullCycleType p).count x=p.cycleType.count x:=by
     intro x hx
     have z:(Multiset.replicate (m - p.cycleType.sum) 1).count x=0 :=
       count_eq_zero.mpr (fun hm=>by
        have:=(mem_replicate.mp hm).2;omega)
     simp [fullCycleType,count_add,z]
   have d:p.cycleType=p.cycleFactorsFinset.val.map (fun c=>c.support.card) :=
     Equiv.Perm.cycleType_def p
   by_cases s:oL p u=k
   · have hpu:p u≠ u:=fun h1=>by have:=(_s p u).mpr h1;omega
     have n:2≤ p.cycleType.count k:=by rw [← b k a1,h,s];simp
     rw [d,Multiset.count_map] at n
     have g:1< (p.cycleFactorsFinset.filter (fun c=>c.support.card=k)).card:=by
       have hfeq:(p.cycleFactorsFinset.filter (fun c=>c.support.card=k)).card =
         (Multiset.filter (fun a:Perm (Fin m)=>k=a.support.card) p.cycleFactorsFinset.val).card:=by
        change (Multiset.filter (fun c:Perm (Fin m)=>c.support.card=k) p.cycleFactorsFinset.val).card=_
        congr 1;apply Multiset.filter_congr;intro c _;exact eq_comm
       omega
     obtain ⟨c,hc_mem,hne_c⟩:=Finset.exists_mem_ne g (p.cycleOf u);simp only [mem_filter] at hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0< c.support.card)
     have t:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc_mem.1 v).mpr hv_supp).symm
     have a0:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp hc_mem.1).2 v hv_supp] at h1
     refine ⟨v,?_,?_⟩
     · intro hsc
       exact hne_c (by rw [← t,hsc.cycleOf_eq])
     · rw [_an a0,t,hc_mem.2]
   · have q:1≤ p.cycleType.count k:=by
       rw [← b k a1,h];simp only [count_cons]
       split_ifs <;> omega
     have f:k ∈ p.cycleType:=count_pos.mp (by omega)
     rw [d,Multiset.mem_map] at f;rcases f with ⟨c,hc_mem,i⟩;have j:c ∈ p.cycleFactorsFinset:=hc_mem
     obtain ⟨v,hv_supp⟩:=Finset.card_pos.mp (by omega:0< c.support.card)
     have t:p.cycleOf v=c :=
       ((eq_cycleOf_of_mem_cycleFactorsFinset_iff p c j v).mpr hv_supp).symm
     have a0:p v≠ v:=by
       have h1:c v≠ v:=mem_support.mp hv_supp
       rwa [(mem_cycleFactorsFinset_iff.mp j).2 v hv_supp] at h1
     have a2:oL p v=k:=by rw [_an a0,t,i]
     exact ⟨v,fun hsc=>s (by rw [_a hsc,a2]),a2⟩
private lemma _G {m:ℕ} (p:Perm (Fin m)):fullCycleType (_f p)=fullCycleType p+{1}:=by
 have hle:=_aQ p;simp only [fullCycleType,_cQ]
 have a:m+1 - p.cycleType.sum=(m - p.cycleType.sum)+1:=by omega
 rw [a,replicate_add,Multiset.replicate_one,add_assoc]
private lemma _Y {d:ℕ} (p:Perm (Fin d)) (m:ℕ):m*(fullCycleType p).count m=(Finset.univ.filter (fun u:Fin d=>oL p u=m)).card:=by
 classical
 rcases m with _|_|m'
 · rw [zero_mul,eq_comm,Finset.card_eq_zero,Finset.filter_eq_empty_iff];intro u _;exact (_cT p u).ne'
 · change 1*(fullCycleType p).count 1=(Finset.univ.filter (fun u:Fin d=>oL p u=1)).card
   have f:(fullCycleType p).count 1=d - p.cycleType.sum:=by
     simp only [fullCycleType,count_add,count_replicate_self]
     have h0:p.cycleType.count 1=0:=count_eq_zero.mpr (fun h=>by
       have:=p.two_le_of_mem_cycleType h;omega)
     omega
   rw [one_mul,f,Perm.sum_cycleType]
   have b:Finset.univ.filter (fun u:Fin d=>oL p u=1)=Finset.univ \ p.support:=by ext u;simp [_s,Perm.mem_support]
   rw [b,Finset.card_sdiff,Finset.inter_univ,card_univ,Fintype.card_fin]
 · set k:=m'+2
   have f:(fullCycleType p).count k=(p.cycleFactorsFinset.filter (fun c=>c.support.card=k)).card:=by
     have g:1≠ k:=by omega
     simp only [fullCycleType,count_add,count_replicate,g,↓reduceIte,add_zero];rw [Perm.cycleType_def,_bo];rfl
   rw [f];let S:=p.cycleFactorsFinset.filter (fun c=>c.support.card=k)
   have i:Finset.univ.filter (fun u:Fin d=>oL p u=k)=S.biUnion (fun c=>c.support):=by
     ext u
     simp only [mem_filter,mem_univ,true_and,Finset.mem_biUnion,S];constructor
     · intro ho
       have a:p u≠ u:=fun hfix=>by rw [(_s p u).mpr hfix] at ho;omega
       have j:p.cycleOf u ∈ p.cycleFactorsFinset :=
         p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr a)
       refine ⟨p.cycleOf u,⟨j,?_⟩,?_⟩
       · rw [← _an a];exact ho
       · rw [Perm.mem_support,Perm.cycleOf_apply_self];exact a
     · rintro ⟨c,⟨hc_mem,hc_card⟩,hu_in⟩
       have l:c u=p u:=(p.mem_cycleFactorsFinset_iff.mp hc_mem).2 u hu_in
       have a:p u≠ u:=by rw [← l];exact Perm.mem_support.mp hu_in
       have e:p.cycleOf u=c:=by
         have h1:p.cycleOf u ∈ p.cycleFactorsFinset :=
           p.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr a)
         by_contra hne
         have hd:=p.cycleFactorsFinset_pairwise_disjoint h1 hc_mem hne u;rcases hd with h0|h0
         · rw [Perm.cycleOf_apply_self] at h0;exact a h0
         · exact Perm.mem_support.mp hu_in h0
       rw [_an a,e,hc_card]
   rw [i,Finset.card_biUnion]
   · calc k*S.card = ∑ _c ∈ S,k:=by rw [Finset.sum_const,smul_eq_mul,mul_comm]
       _ = ∑ c ∈ S,c.support.card:=Finset.sum_congr rfl (fun c hc=>(mem_filter.mp hc).2.symm)
   · intro c1 n c2 o hne;have hd:=p.cycleFactorsFinset_pairwise_disjoint (mem_filter.mp n).1 (mem_filter.mp o).1 hne;exact hd.disjoint_support
private lemma _d {d m:ℕ} {p:Perm (Fin d)} (hm:m ∈ fullCycleType p):∃ u:Fin d,oL p u=m:=by
 classical
 have c:0< (fullCycleType p).count m:=count_pos.mpr hm
 have a:0< m:=by
  by_contra h0
  have e:m=0:=by omega
  subst e;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h|⟨_,h⟩
  · have:=p.two_le_of_mem_cycleType h;omega
  · omega
 have b:0< (Finset.univ.filter (fun u:Fin d=>oL p u=m)).card:=by rw [← _Y];exact Nat.mul_pos a c
 rcases Finset.card_pos.mp b with ⟨u,hu⟩;exact ⟨u,(mem_filter.mp hu).2⟩
private lemma _X {d:ℕ} (p:Perm (Fin d)) (u:Fin d):oL p u ∈ fullCycleType p:=by
 classical
 rw [← count_pos];have h1:=_Y p (oL p u)
 have b:u ∈ Finset.univ.filter (fun v:Fin d=>oL p v=oL p u):=by simp
 have a:0< (Finset.univ.filter (fun v:Fin d=>oL p v=oL p u)).card :=
  Finset.card_pos.mpr ⟨u,b⟩
 rw [← h1] at a;exact Nat.pos_of_mul_pos_left a
private lemma _az {d:ℕ} {a b c:Multiset ℕ} (h:∃ x y z:Perm (Fin d), fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c∧x*y*z=1∧Transitive x y z):∃ x y z:Perm (Fin d), fullCycleType x=b∧fullCycleType y=c∧fullCycleType z=a∧x*y*z=1∧Transitive x y z:=by
 rcases h with ⟨x,y,z,m,n,o,l,p⟩
 have e:y*z*x=1:=by
  calc y*z*x=x⁻¹ * (x*y*z)*x:=by group
   _=1:=by rw [l];group
 have f:Transitive y z x:=by
  have k:({x,y,z}:Set (Perm (Fin d)))={y,z,x}:=by ext g;simp only [mem_insert_iff,mem_singleton_iff];tauto
  intro i j;rcases p i j with ⟨g,hg,q⟩;exact ⟨g,k ▸ hg,q⟩
 exact ⟨y,z,x,n,o,m,e,f⟩
private lemma _Q {d₁ d₂:ℕ} (p₁:Perm (Fin d₁)) (p₂:Perm (Fin d₂)):fullCycleType (_i p₁ p₂)=fullCycleType p₁ + fullCycleType p₂:=by
 classical
 ext m
 by_cases hm:m=0
 · subst hm
   have h0:∀ {d:ℕ} (p:Perm (Fin d)),(fullCycleType p).count 0=0:=fun p =>
    count_eq_zero.mpr (fun hmem=>by
     simp only [fullCycleType,mem_add,mem_replicate] at hmem;rcases hmem with n|⟨_,h1⟩
     · have:=two_le_of_mem_cycleType n;omega
     · omega)
   rw [count_add,h0,h0,h0]
 · have c:0< m:=Nat.pos_of_ne_zero hm;apply Nat.eq_of_mul_eq_mul_left c;rw [count_add,mul_add,_Y,_Y,_Y]
   have e:(Finset.univ.filter (fun x:Fin (d₁ + d₂)=>oL (_i p₁ p₂) x=m)) =
     (Finset.univ.filter (fun i:Fin d₁=>oL p₁ i=m)).image (fun i=>finSumFinEquiv (Sum.inl i)) ∪
     (Finset.univ.filter (fun j:Fin d₂=>oL p₂ j=m)).image (fun j=>finSumFinEquiv (Sum.inr j)):=by
    ext x
    obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
    cases s with
    | inl i =>
     simp only [mem_filter,mem_univ,true_and,mem_union, mem_image,_a7]
     constructor
     · intro hi;left;exact ⟨i,hi,rfl⟩
     · rintro (⟨k,hk,hkeq⟩|⟨k,_,hkeq⟩)
       · have:=Sum.inl.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
       · exact absurd (finSumFinEquiv.injective hkeq) Sum.inr_ne_inl
    | inr j =>
     simp only [mem_filter,mem_univ,true_and,mem_union, mem_image,_ad]
     constructor
     · intro hj;right;exact ⟨j,hj,rfl⟩
     · rintro (⟨k,_,hkeq⟩|⟨k,hk,hkeq⟩)
       · exact absurd (finSumFinEquiv.injective hkeq) Sum.inl_ne_inr
       · have:=Sum.inr.inj (finSumFinEquiv.injective hkeq);exact this ▸ hk
   have f:Disjoint
     ((Finset.univ.filter (fun i:Fin d₁=>oL p₁ i=m)).image (fun i=>finSumFinEquiv (Sum.inl i)))
     ((Finset.univ.filter (fun j:Fin d₂=>oL p₂ j=m)).image (fun j=>finSumFinEquiv (Sum.inr j))):=by
    rw [Finset.disjoint_left];intro x g l;rcases mem_image.mp g with ⟨i,_,rfl⟩;rcases mem_image.mp l with ⟨j,_,o⟩;exact Sum.inr_ne_inl (finSumFinEquiv.injective o)
   rw [e,Finset.card_union_of_disjoint f, card_image_of_injective _ (fun a b h=>Sum.inl.inj (finSumFinEquiv.injective h)), card_image_of_injective _ (fun a b h=>Sum.inr.inj (finSumFinEquiv.injective h))]
private lemma _bx {d₁ d₂:ℕ}
  {x₁ y₁ z₁:Perm (Fin d₁)} {x₂ y₂ z₂:Perm (Fin d₂)}
  (c:x₁*y₁*z₁=1) (d:x₂*y₂*z₂=1)
  (u₁:Fin d₁) (u₂:Fin d₂) :
  let i₁:=finSumFinEquiv (Sum.inl u₁);let i₂:=finSumFinEquiv (Sum.inr u₂);let j₁:=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂:=finSumFinEquiv (Sum.inr (y₂ u₂))
  (_i x₁ x₂*swap j₁ j₂)*(_i y₁ y₂*swap i₁ i₂)*_i z₁ z₂=1:=by
 intro i₁ i₂ j₁ j₂
 have j:swap j₁ j₂*_i y₁ y₂=_i y₁ y₂*swap i₁ i₂:=by
  apply Equiv.ext;intro x;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective x
  cases s with
  | inl a =>
   simp only [mul_apply,_av]
   by_cases ha:a=u₁
   · subst ha;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inl a))=i₂:=swap_apply_left i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inl (y₁ a)))=j₂:=swap_apply_left j₁ j₂;rw [h1,h2];exact (_aq y₁ y₂ u₂).symm
   · have e:finSumFinEquiv (Sum.inl a)≠ i₁:=fun h=>ha (Sum.inl.inj (finSumFinEquiv.injective h));have f:finSumFinEquiv (Sum.inl a)≠ i₂:=fun h=>Sum.inl_ne_inr (finSumFinEquiv.injective h)
     have g:finSumFinEquiv (Sum.inl (y₁ a))≠ j₁:=fun h =>
      ha (y₁.injective (Sum.inl.inj (finSumFinEquiv.injective h)))
     have i:finSumFinEquiv (Sum.inl (y₁ a))≠ j₂:=fun h=>Sum.inl_ne_inr (finSumFinEquiv.injective h);rw [swap_apply_of_ne_of_ne e f,swap_apply_of_ne_of_ne g i,_av]
  | inr b =>
   simp only [mul_apply,_aq]
   by_cases hb:b=u₂
   · subst hb;have h1:swap i₁ i₂ (finSumFinEquiv (Sum.inr b))=i₁:=swap_apply_right i₁ i₂;have h2:swap j₁ j₂ (finSumFinEquiv (Sum.inr (y₂ b)))=j₁:=swap_apply_right j₁ j₂;rw [h1,h2];exact (_av y₁ y₂ u₁).symm
   · have e:finSumFinEquiv (Sum.inr b)≠ i₁:=fun h=>Sum.inr_ne_inl (finSumFinEquiv.injective h);have f:finSumFinEquiv (Sum.inr b)≠ i₂:=fun h=>hb (Sum.inr.inj (finSumFinEquiv.injective h));have g:finSumFinEquiv (Sum.inr (y₂ b))≠ j₁:=fun h=>Sum.inr_ne_inl (finSumFinEquiv.injective h)
     have i:finSumFinEquiv (Sum.inr (y₂ b))≠ j₂:=fun h =>
      hb (y₂.injective (Sum.inr.inj (finSumFinEquiv.injective h)))
     rw [swap_apply_of_ne_of_ne e f,swap_apply_of_ne_of_ne g i,_aq]
 calc (_i x₁ x₂*swap j₁ j₂)*(_i y₁ y₂*swap i₁ i₂)*_i z₁ z₂
   = _i x₁ x₂*(swap j₁ j₂*_i y₁ y₂)*swap i₁ i₂*_i z₁ z₂:=by group
  _=_i x₁ x₂*(_i y₁ y₂*swap i₁ i₂)*swap i₁ i₂*_i z₁ z₂:=by rw [j]
  _=_i x₁ x₂*_i y₁ y₂*(swap i₁ i₂*swap i₁ i₂)*_i z₁ z₂:=by group
  _=_i x₁ x₂*_i y₁ y₂*_i z₁ z₂:=by rw [swap_mul_self,mul_one]
  _=_i (x₁*y₁*z₁) (x₂*y₂*z₂):=by rw [_bn,_bn]
  _=1:=by rw [c,d,_bF]
private lemma _bl {d₁ d₂:ℕ}
  {x₁ y₁ z₁:Perm (Fin d₁)} {x₂ y₂ z₂:Perm (Fin d₂)}
  (h:x₁*y₁*z₁=1) (i:x₂*y₂*z₂=1)
  (r:Transitive x₁ y₁ z₁) (s:Transitive x₂ y₂ z₂)
  (u₁:Fin d₁) (u₂:Fin d₂) :
  let i₁:=finSumFinEquiv (Sum.inl u₁);let i₂:=finSumFinEquiv (Sum.inr u₂);let j₁:=finSumFinEquiv (Sum.inl (y₁ u₁));let j₂:=finSumFinEquiv (Sum.inr (y₂ u₂))
  Transitive (_i x₁ x₂*swap j₁ j₂) (_i y₁ y₂*swap i₁ i₂) (_i z₁ z₂):=by
 intro i₁ i₂ j₁ j₂;have w:=_bx h i u₁ u₂;rw [_B w];set y':=_i y₁ y₂*swap i₁ i₂;set z':=_i z₁ z₂;set G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d₁ + d₂))))
 have j:y' ∈ G:=subset_closure (by simp)
 have l:z' ∈ G:=subset_closure (by simp)
 have o:¬ (_i y₁ y₂).SameCycle i₁ i₂:=_q y₁ y₂ u₁ u₂
 have m:∀ a b:Fin (d₁ + d₂),(_i y₁ y₂).SameCycle a b→∃ g ∈ G,g a=b:=by
  intro a b a4
  have a8:y'.SameCycle a b:=by
   by_cases a2:(_i y₁ y₂).SameCycle i₁ a
   · have a9:(_i y₁ y₂).SameCycle i₁ b:=a2.trans a4;have h1:=(_l (_i y₁ y₂) o a).mpr (Or.inl a2);have h2:=(_l (_i y₁ y₂) o b).mpr (Or.inl a9);exact h1.symm.trans h2
   · by_cases a3:(_i y₁ y₂).SameCycle i₂ a
     · have aa:(_i y₁ y₂).SameCycle i₂ b:=a3.trans a4;have h1:=(_l (_i y₁ y₂) o a).mpr (Or.inr a3);have h2:=(_l (_i y₁ y₂) o b).mpr (Or.inr aa);exact h1.symm.trans h2
     · exact (_ak (_i y₁ y₂) a2 a3).mpr a4
  rcases a8 with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G j k,hk⟩
 have c:∀ a b:Fin d₁,
   ∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl b):=by
  intro a b;have h1:=(_B h).mp r a b;rcases h1 with ⟨g₁,z,rfl⟩
  induction z using closure_induction generalizing a with
  | mem x hx =>
   simp only [mem_insert_iff,mem_singleton_iff] at hx;rcases hx with a5|a6
   · rw [a5];exact m _ _ ((_aj y₁ y₂ a (y₁ a)).mpr ⟨1,by simp⟩)
   · rw [a6];exact ⟨z',l,_av z₁ z₂ a⟩
  | one=>exact ⟨1,Subgroup.one_mem G,rfl⟩
  | mul x₁ x₂ _ _ ih1 ih2 =>
   rcases ih2 a with ⟨g2,t,e⟩;rcases ih1 (x₂ a) with ⟨g1,u,f⟩
   exact ⟨g1*g2,Subgroup.mul_mem G u t,by rw [mul_apply,e,f];rfl⟩
  | inv x _ ih =>
   rcases ih (x⁻¹ a) with ⟨g,hg,a0⟩;rw [_E] at a0;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr a0.symm⟩
 have d:∀ a b:Fin d₂,
   ∃ g ∈ G,g (finSumFinEquiv (Sum.inr a))=finSumFinEquiv (Sum.inr b):=by
  intro a b;have h2:=(_B i).mp s a b;rcases h2 with ⟨g₂,a1,rfl⟩
  induction a1 using closure_induction generalizing a with
  | mem x hx =>
   simp only [mem_insert_iff,mem_singleton_iff] at hx;rcases hx with a5|a6
   · rw [a5];exact m _ _ ((_aw y₁ y₂ a (y₂ a)).mpr ⟨1,by simp⟩)
   · rw [a6];exact ⟨z',l,_aq z₁ z₂ a⟩
  | one=>exact ⟨1,Subgroup.one_mem G,rfl⟩
  | mul x₁ x₂ _ _ ih1 ih2 =>
   rcases ih2 a with ⟨g2,t,e⟩;rcases ih1 (x₂ a) with ⟨g1,u,f⟩
   exact ⟨g1*g2,Subgroup.mul_mem G u t,by rw [mul_apply,e,f];rfl⟩
  | inv x _ ih =>
   rcases ih (x⁻¹ a) with ⟨g,hg,a0⟩;rw [_E] at a0;exact ⟨g⁻¹,Subgroup.inv_mem G hg,(Perm.inv_eq_iff_eq).mpr a0.symm⟩
 have n:∃ g ∈ G,g i₁=finSumFinEquiv (Sum.inr (y₂ u₂)):=by refine ⟨y',j,?_⟩;change _i y₁ y₂ (swap i₁ i₂ i₁)=finSumFinEquiv (Sum.inr (y₂ u₂));rw [swap_apply_left,_aq]
 intro p q;obtain ⟨sp,rfl⟩:=finSumFinEquiv.surjective p;obtain ⟨sq,rfl⟩:=finSumFinEquiv.surjective q
 cases sp with
 | inl a =>
  cases sq with
  | inl b=>exact c a b
  | inr b =>
   rcases c a u₁ with ⟨g1,u,f⟩;rcases n with ⟨gb,a7,v⟩;rcases d (y₂ u₂) b with ⟨g2,t,e⟩
   exact ⟨g2*gb*g1,Subgroup.mul_mem G (Subgroup.mul_mem G t a7) u,by
     rw [mul_apply,mul_apply,f,show finSumFinEquiv (Sum.inl u₁)=i₁ from rfl,
       v,e]⟩
 | inr a =>
  cases sq with
  | inr b=>exact d a b
  | inl b =>
   rcases d a (y₂ u₂) with ⟨g1,u,f⟩;rcases n with ⟨gb,a7,v⟩;rcases c u₁ b with ⟨g2,t,e⟩
   have y:gb⁻¹ (finSumFinEquiv (Sum.inr (y₂ u₂)))=i₁ :=
     (Perm.inv_eq_iff_eq).mpr v.symm
   exact ⟨g2*gb⁻¹ * g1,Subgroup.mul_mem G (Subgroup.mul_mem G t (Subgroup.inv_mem G a7)) u,by
     rw [mul_apply,mul_apply,f,y,
       show i₁=finSumFinEquiv (Sum.inl u₁) from rfl,e]⟩
private lemma _bB {m:ℕ} {x y z:Perm (Fin m)} (r:x*y*z=1)
   (aa:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_f x*ty;let y':=_f y*t;let z':=_f z
   x'*y'*z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL y' 0=oL y u+1∧oL z' 0=1∧y'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e∧¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL z' e.succ=oL z e∧(∀ f:Fin m,z'.SameCycle e.succ f.succ↔z.SameCycle e f)):=by
 intro t ty x' y' z'
 have c:_f y*t=ty*_f y:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_x,_p]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_x,_p]
     · have a2:i.succ≠ u.succ:=fun h=>hi (Fin.succ_injective _ h);have a3:(y i).succ≠(y u).succ:=fun h=>hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_p,swap_apply_of_ne_of_ne a2 (Fin.succ_ne_zero i), swap_apply_of_ne_of_ne a3 (Fin.succ_ne_zero (y i))]
 have w:x'*y'*z'=1:=by
   calc x'*y'*z'=_f x*ty*(_f y*t)*_f z:=rfl
     _=_f x*ty*(ty*_f y)*_f z:=by rw [c]
     _=_f x*(ty*ty)*_f y*_f z:=by group
     _=_f x*_f y*_f z:=by simp [ty]
     _=_f (x*y*z):=by rw [← _bz,← _bz]
     _=1:=by rw [r,_cF]
 have a4:Transitive x' y' z':=by
   rw [_B w];have n:=(_B r).mp aa;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have a1:y' ∈ G:=subset_closure (by simp)
   have ab:z' ∈ G:=subset_closure (by simp)
   have ac:y' 0=(y u).succ:=by simp [y',t,_p]
   have l:∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,⟨z',ab,rfl⟩⟩
     by_cases a8:a=u
     · subst a8
       exact ⟨y'*y',G.mul_mem a1 a1,by simp [y',t,_x,_p]⟩
     · have a5:a.succ≠ u.succ:=fun h=>a8 (Fin.succ_injective _ h)
       exact ⟨y',a1,by simp [y',t,swap_apply_of_ne_of_ne a5 (Fin.succ_ne_zero a),_p]⟩
   have a0:∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 a6
     induction a6 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl|rfl
       · exact (l a).1
       · exact (l a).2
     | one=>intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,aj,h2⟩;rcases ih1 (f2 a) with ⟨g1,ak,h1⟩
       exact ⟨g1*g2,G.mul_mem ak aj,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_T g]
   have b:∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases n (y u) i with ⟨g0,a6,a7⟩;rcases a0 g0 a6 (y u) with ⟨g,hg,al⟩
     exact ⟨g*y',G.mul_mem hg a1,by simp [ac,al,a7]⟩
   intro i j
   have ad:∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ b i
   have ae:∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ b j
   rcases ad with ⟨gi,a7,hi⟩;rcases ae with ⟨gj,am,hj⟩
   exact ⟨gj*gi⁻¹,G.mul_mem am (G.inv_mem a7),by simp [← hi,hj]⟩
 have af:¬ (_f x).SameCycle (y u).succ 0:=_b x (y u);have q:¬ (_f y).SameCycle u.succ 0:=_b y u
 have ag:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by have h:=_v (_f x) af;rw [_G,_m,_C] at h;have d:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [d] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have ah:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by have h:=_v (_f y) q;rw [_G,_m,_C] at h;have d:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [d] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have ai:fullCycleType z'=fullCycleType z+{1}:=_G z
 have k:y'.SameCycle u.succ 0 :=
   (_l (_f y) q 0).mpr (Or.inr (SameCycle.refl _ 0))
 have o:oL y' 0=oL y u+1:=by rw [← _a k,_N (_f y) q,_m,_C]
 have p:oL z' 0=1:=_C z;refine ⟨w,a4,ag,ah,ai,o,p,k,?_,?_,?_⟩
 · intro e a5
   have h1:¬ (_f y).SameCycle u.succ e.succ:=fun h =>
     a5 ((_g y u e).mp h)
   have h2:¬ (_f y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _b y e h.symm
   refine ⟨by rw [_U (_f y) h1 h2,_m],fun hsc => ?_⟩
   rcases (_l (_f y) q e.succ).mp hsc with ha|hb
   · exact h1 ha
   · exact h2 hb
 · intro e a9;have h1:(_f y).SameCycle u.succ e.succ:=(_g y u e).mpr a9
   have hsc:y'.SameCycle u.succ e.succ :=
     (_l (_f y) q e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _a hsc,_N (_f y) q,_m,_C, _a a9]
 · intro e;exact ⟨_m z e,fun f=>_g z e f⟩
private lemma _b7 {m:ℕ} {x y z:Perm (Fin m)} (r:x*y*z=1)
   (aa:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let ty:=swap (y u).succ (0:Fin (m+1));let x':=_f x*ty;let y':=_f y;let z':=t*_f z
   x'*y'*z'=1∧Transitive x' y' z' ∧
   fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1} ∧
   fullCycleType y'=fullCycleType y+{1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   oL y' 0=1∧oL z' 0=oL z u+1∧z'.SameCycle u.succ 0 ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e∧¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,oL y' e.succ=oL y e∧(∀ f:Fin m,y'.SameCycle e.succ f.succ↔y.SameCycle e f)):=by
 intro t ty x' y' z'
 have c:ty*_f y=_f y*t:=by
   ext v
   refine Fin.cases ?_ (fun i => ?_) v
   · simp [t,ty,_x,_p]
   · by_cases hi:i=u
     · subst hi;simp [t,ty,_x,_p]
     · have a2:i.succ≠ u.succ:=fun h=>hi (Fin.succ_injective _ h);have a3:(y i).succ≠(y u).succ:=fun h=>hi (y.injective (Fin.succ_injective _ h))
       simp [t,ty,_p,swap_apply_of_ne_of_ne a2 (Fin.succ_ne_zero i), swap_apply_of_ne_of_ne a3 (Fin.succ_ne_zero (y i))]
 have w:x'*y'*z'=1:=by
   calc x'*y'*z'=_f x*(ty*_f y)*(t*_f z):=by simp [x',y',z',mul_assoc]
     _=_f x*(_f y*t)*(t*_f z):=by rw [c]
     _=_f x*_f y*(t*t)*_f z:=by group
     _=_f x*_f y*_f z:=by simp [t]
     _=_f (x*y*z):=by rw [← _bz,← _bz]
     _=1:=by rw [r,_cF]
 have a4:Transitive x' y' z':=by
   rw [_B w];have n:=(_B r).mp aa;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have ab:y' ∈ G:=subset_closure (by simp)
   have a1:z' ∈ G:=subset_closure (by simp)
   have ac:z' 0=u.succ:=by simp [z',t,_x]
   have l:∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨⟨y',ab,rfl⟩,?_⟩
     by_cases a8:z a=u
     · exact ⟨z'*z',G.mul_mem a1 a1,by simp [z',t,_p,_x,a8]⟩
     · have a5:(z a).succ≠ u.succ:=fun h=>a8 (Fin.succ_injective _ h)
       exact ⟨z',a1,by simp [z',t,_p,swap_apply_of_ne_of_ne a5 (Fin.succ_ne_zero (z a))]⟩
   have a0:∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 a6
     induction a6 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl|rfl
       · exact (l a).1
       · exact (l a).2
     | one=>intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,aj,h2⟩;rcases ih1 (f2 a) with ⟨g1,ak,h1⟩
       exact ⟨g1*g2,G.mul_mem ak aj,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_T g]
   have b:∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases n u i with ⟨g0,a6,a7⟩;rcases a0 g0 a6 u with ⟨g,hg,al⟩
     exact ⟨g*z',G.mul_mem hg a1,by simp [ac,al,a7]⟩
   intro i j
   have ad:∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ b i
   have ae:∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ b j
   rcases ad with ⟨gi,a7,hi⟩;rcases ae with ⟨gj,am,hj⟩
   exact ⟨gj*gi⁻¹,G.mul_mem am (G.inv_mem a7),by simp [← hi,hj]⟩
 have af:¬ (_f x).SameCycle (y u).succ 0:=_b x (y u);have q:¬ (_f z).SameCycle u.succ 0:=_b z u
 have ag:fullCycleType x'+{oL x (y u)}=fullCycleType x+{oL x (y u)+1}:=by have h:=_v (_f x) af;rw [_G,_m,_C] at h;have d:({oL x (y u),1}:Multiset ℕ)={oL x (y u)}+{1}:=rfl;rw [d] at h;simpa [x',ty,add_assoc,add_comm,add_left_comm] using h
 have ah:fullCycleType y'=fullCycleType y+{1}:=_G y
 have ai:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by have h:=_R (_f z) q;rw [_G,_m,_C] at h;have d:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [d] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 have k:z'.SameCycle u.succ 0 :=
   (_j (_f z) q 0).mpr (Or.inr (SameCycle.refl _ 0))
 have o:oL y' 0=1:=_C y
 have p:oL z' 0=oL z u+1:=by rw [← _a k,_ah (_f z) q,_m,_C]
 refine ⟨w,a4,ag,ah,ai,o,p,k,?_,?_,?_⟩
 · intro e a5
   have h1:¬ (_f z).SameCycle u.succ e.succ:=fun h =>
     a5 ((_g z u e).mp h)
   have h2:¬ (_f z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _b z e h.symm
   refine ⟨by rw [_a1 (_f z) h1 h2,_m],fun hsc => ?_⟩
   rcases (_j (_f z) q e.succ).mp hsc with ha|hb
   · exact h1 ha
   · exact h2 hb
 · intro e a9;have h1:(_f z).SameCycle u.succ e.succ:=(_g z u e).mpr a9
   have hsc:z'.SameCycle u.succ e.succ :=
     (_j (_f z) q e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _a hsc,_ah (_f z) q,_m,_C, _a a9]
 · intro e;exact ⟨_m y e,fun f=>_g y e f⟩
private lemma _bd {m:ℕ} {x y z:Perm (Fin m)} (n:x*y*z=1)
   (a7:Transitive x y z) (u:Fin m) :
   let t:=swap u.succ (0:Fin (m+1));let x':=t*_f x*t;let y':=t*_f y;let z':=_f z*t
   x'*y'*z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=fullCycleType x+{1} ∧
   fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1} ∧
   fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1} ∧
   (∀ e:Fin m,¬ y.SameCycle u e→ oL y' e.succ=oL y e∧¬ y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,y.SameCycle u e→ oL y' e.succ=oL y e+1∧y'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,¬ z.SameCycle u e→ oL z' e.succ=oL z e∧¬ z'.SameCycle u.succ e.succ) ∧
   (∀ e:Fin m,z.SameCycle u e→ oL z' e.succ=oL z e+1∧z'.SameCycle u.succ e.succ):=by
 intro t x' y' z'
 have o:x'*y'*z'=1:=by
   calc x'*y'*z'=t*_f x*(t*t)*_f y*_f z*t:=by simp only [x',y',z',mul_assoc]
     _=t*(_f x*_f y*_f z)*t:=by simp [t,mul_assoc]
     _=t*_f (x*y*z)*t:=by rw [← _bz,← _bz]
     _=1:=by rw [n,_cF,mul_one];simp [t]
 have a1:Transitive x' y' z':=by
   rw [_B o];have k:=(_B n).mp a7;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (m+1))))
   have v:y' ∈ G:=subset_closure (by simp)
   have a2:z' ∈ G:=subset_closure (by simp)
   have a8:y' 0=u.succ:=by simp [y',t,_x]
   have d:∀ a:Fin m,
       (∃ g ∈ G,g a.succ=(y a).succ)∧(∃ g ∈ G,g a.succ=(z a).succ):=by
     intro a;refine ⟨?_,?_⟩
     · by_cases a5:y a=u
       · exact ⟨y'*y',G.mul_mem v v,by simp [y',t,_p,_x,a5]⟩
       · have l:(y a).succ≠ u.succ:=fun h=>a5 (Fin.succ_injective _ h)
         exact ⟨y',v,by simp [y',t,_p,swap_apply_of_ne_of_ne l (Fin.succ_ne_zero (y a))]⟩
     · by_cases a6:a=u
       · subst a6
         exact ⟨z'*z',G.mul_mem a2 a2,by simp [z',t,_x,_p]⟩
       · have l:a.succ≠ u.succ:=fun h=>a6 (Fin.succ_injective _ h)
         exact ⟨z',a2,by simp [z',t,swap_apply_of_ne_of_ne l (Fin.succ_ne_zero a),_p]⟩
   have p:∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin m))),
       ∀ a:Fin m,∃ g ∈ G,g a.succ=(g0 a).succ:=by
     intro g0 a3
     induction a3 using closure_induction with
     | mem s hs =>
       intro a;rcases hs with rfl|rfl
       · exact (d a).1
       · exact (d a).2
     | one=>intro a;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro a;rcases ih2 a with ⟨g2,ae,h2⟩;rcases ih1 (f2 a) with ⟨g1,af,h1⟩
       exact ⟨g1*g2,G.mul_mem af ae,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro a;rcases ih (f⁻¹ a) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (f⁻¹ a).succ=a.succ:=by simpa using h
       rw [← h',_T g]
   have b:∀ i:Fin m,∃ g ∈ G,g 0=i.succ:=by
     intro i;rcases k u i with ⟨g0,a3,a4⟩;rcases p g0 a3 u with ⟨g,hg,ag⟩
     exact ⟨g*y',G.mul_mem hg v,by simp [a8,ag,a4]⟩
   intro i j
   have a9:∃ g ∈ G,g 0=i:=Fin.cases ⟨1,G.one_mem,rfl⟩ b i
   have aa:∃ g ∈ G,g 0=j:=Fin.cases ⟨1,G.one_mem,rfl⟩ b j
   rcases a9 with ⟨gi,a4,hi⟩;rcases aa with ⟨gj,ah,hj⟩
   exact ⟨gj*gi⁻¹,G.mul_mem ah (G.inv_mem a4),by simp [← hi,hj]⟩
 have w:¬ (_f y).SameCycle u.succ 0:=_b y u;have a0:¬ (_f z).SameCycle u.succ 0:=_b z u
 have ab:fullCycleType x'=fullCycleType x+{1}:=by
   have q:t=t⁻¹ := by simp [t]
   rw [show x'=t*_f x*t⁻¹ by rw [← q],_aV,_G]
 have ac:fullCycleType y'+{oL y u}=fullCycleType y+{oL y u+1}:=by have h:=_R (_f y) w;rw [_G,_m,_C] at h;have c:({oL y u,1}:Multiset ℕ)={oL y u}+{1}:=rfl;rw [c] at h;simpa [y',t,add_assoc,add_comm,add_left_comm] using h
 have ad:fullCycleType z'+{oL z u}=fullCycleType z+{oL z u+1}:=by have h:=_v (_f z) a0;rw [_G,_m,_C] at h;have c:({oL z u,1}:Multiset ℕ)={oL z u}+{1}:=rfl;rw [c] at h;simpa [z',t,add_assoc,add_comm,add_left_comm] using h
 refine ⟨o,a1,ab,ac,ad,?_,?_,?_,?_⟩
 · intro e l
   have h1:¬ (_f y).SameCycle u.succ e.succ:=fun h =>
     l ((_g y u e).mp h)
   have h2:¬ (_f y).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _b y e h.symm
   refine ⟨by rw [_a1 (_f y) h1 h2,_m],fun hsc => ?_⟩
   rcases (_j (_f y) w e.succ).mp hsc with ha|hb
   · exact h1 ha
   · exact h2 hb
 · intro e r;have h1:(_f y).SameCycle u.succ e.succ:=(_g y u e).mpr r
   have hsc:y'.SameCycle u.succ e.succ :=
     (_j (_f y) w e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _a hsc,_ah (_f y) w,_m,_C, _a r]
 · intro e l
   have h1:¬ (_f z).SameCycle u.succ e.succ:=fun h =>
     l ((_g z u e).mp h)
   have h2:¬ (_f z).SameCycle (0:Fin (m+1)) e.succ:=fun h =>
     _b z e h.symm
   refine ⟨by rw [_U (_f z) h1 h2,_m],fun hsc => ?_⟩
   rcases (_l (_f z) a0 e.succ).mp hsc with ha|hb
   · exact h1 ha
   · exact h2 hb
 · intro e r;have h1:(_f z).SameCycle u.succ e.succ:=(_g z u e).mpr r
   have hsc:z'.SameCycle u.succ e.succ :=
     (_l (_f z) a0 e.succ).mpr (Or.inl h1)
   refine ⟨?_,hsc⟩
   rw [← _a hsc,_N (_f z) a0,_m,_C, _a r]
private def _Z (d:ℕ) (b c:Multiset ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (g:Fin d),
  x*y*z=1∧Transitive x y z ∧
  oL x g=b.card+c.card - 1 ∧
  fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
  fullCycleType y=b∧fullCycleType z=c ∧
  (∀ u:Fin d,∃ w:Fin d,y.SameCycle u w∧x.SameCycle g (y w)) ∧
  (∀ u:Fin d,∃ w:Fin d,z.SameCycle u w∧x.SameCycle g (y w))
private lemma _at {d d':ℕ} (h:d=d') {b c:Multiset ℕ} (ht:_Z d b c):_Z d' b c:=by subst h;exact ht
private lemma _aD {d:ℕ} {b c:Multiset ℕ} (ht:_Z d b c):_Z d c b:=by
 rcases ht with ⟨x,y,z,g,k,t,n,a0,a1,a2,a3,a4⟩
 have f:x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y*z*x)⁻¹ := by group
    _=(x⁻¹ * (x*y*z)*x)⁻¹ := by group
    _=1:=by rw [k];group
 have l:Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have m:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
      Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
    rw [closure_le];intro s hs;simp only [mem_insert_iff,mem_singleton_iff] at hs
    rcases hs with hs|hs|hs <;> rw [hs]
    · exact inv_inv x ▸ Subgroup.inv_mem _ (subset_closure (by simp))
    · exact inv_inv y ▸ Subgroup.inv_mem _ (subset_closure (by simp))
    · exact inv_inv z ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   intro i j;rcases t i j with ⟨p,hp,a5⟩;exact ⟨p,m hp,a5⟩
 have r:z⁻¹ = x*y:=by
   calc z⁻¹ = (x*y*z)*z⁻¹ := by rw [k,one_mul]
    _=x*y:=by group
 have a:∀ w:Fin d,x⁻¹.SameCycle g (z⁻¹ w)↔x.SameCycle g (y w):=by
   intro w;rw [_a9,r,mul_apply]
   exact ⟨fun h=>h.trans ⟨-1,by simp⟩,fun h=>h.trans ⟨1,rfl⟩⟩
 have e:oL x⁻¹ g=oL x g:=by simp only [oL];congr 1;apply Finset.ext;intro v;simp only [_k];exact _a9 x g v
 refine ⟨x⁻¹,z⁻¹,y⁻¹,g,f,l,?_,?_,?_,?_,?_,?_⟩
 · rw [e,n,add_comm]
 · rw [_z,a0,add_comm]
 · rw [_z,a2]
 · rw [_z,a1]
 · intro u;rcases a4 u with ⟨w,o,q⟩;exact ⟨w,(_a9 z u w).mpr o,(a w).mpr q⟩
 · intro u;rcases a3 u with ⟨w,o,q⟩;exact ⟨w,(_a9 y u w).mpr o,(a w).mpr q⟩
private lemma _cD:_Z 1 {1} {1}:=by
 refine ⟨1,1,1,0,by simp,fun i j=>⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩,
   ?_,?_,?_,?_,
   fun u=>⟨0,by rw [Subsingleton.elim u 0],by simp⟩,
   fun u=>⟨0,by rw [Subsingleton.elim u 0],by simp⟩⟩
 · simp [oL,_au (rfl:(1:Perm (Fin 1)) 0=0)]
 · simp [fullCycleType]
 · simp [fullCycleType]
 · simp [fullCycleType]
private lemma _cE (r:ℕ):∀ {d k s1 s2:ℕ} {b c:Multiset ℕ}, k≤ d→(∃ (x y z:Perm (Fin d)) (g u:Fin d), x*y*z=1∧Transitive x y z∧oL x g=k∧fullCycleType x=k::ₘMultiset.replicate (d - k) 1∧fullCycleType y=s1::ₘb∧fullCycleType z=s2::ₘc∧oL y u=s1∧oL z u=s2∧(∀ v:Fin d,∃ w:Fin d,y.SameCycle v w∧x.SameCycle g (y w))∧(∀ v:Fin d,∃ w:Fin d,z.SameCycle v w∧x.SameCycle g (y w)))→∃ (x y z:Perm (Fin (d+r))) (g u:Fin (d+r)), x*y*z=1∧Transitive x y z∧oL x g=k∧fullCycleType x=k::ₘMultiset.replicate (d+r - k) 1∧fullCycleType y=(s1+r)::ₘb∧fullCycleType z=(s2+r)::ₘc∧oL y u=s1+r∧oL z u=s2+r∧(∀ v:Fin (d+r),∃ w:Fin (d+r),y.SameCycle v w∧x.SameCycle g (y w))∧(∀ v:Fin (d+r),∃ w:Fin (d+r),z.SameCycle v w∧x.SameCycle g (y w)):=by
 induction r with
 | zero=>intro d k s1 s2 b c _ h;simpa using h
 | succ r ih =>
  intro d k s1 s2 b c hk h0;rcases ih hk h0 with ⟨x,y,z,g,u,a9,af,aa,ag,ah,ai,ab,ac,ad,ae⟩;rcases _bd a9 af u with ⟨hxyz',htr',hfx',hfy',hfz',_,a3,_,a4⟩;let t:=swap u.succ (0:Fin (d+r+1));let x':=t*_f x*t;let y':=t*_f y;let z':=_f z*t;let g':=t g.succ
  have i:∀ a b:Fin (d+r+1),x'.SameCycle a b↔(_f x).SameCycle (t a) (t b):=by
    intro a b
    have m:x'=t*_f x*t⁻¹ := by simp [x',t]
    rw [m];constructor
    · rintro ⟨n,hn⟩
      refine ⟨n,?_⟩;have h1:(t*_f x*t⁻¹) ^ n=t*(_f x) ^ n*t⁻¹ := conj_zpow;rw [h1,mul_apply,mul_apply] at hn;have h2:=congrArg t hn
      have a5:t⁻¹ a=t a:=by simp [t]
      rw [a5] at h2;simpa [t] using h2
    · rintro ⟨n,hn⟩
      refine ⟨n,?_⟩;have h1:(t*_f x*t⁻¹) ^ n=t*(_f x) ^ n*t⁻¹ := conj_zpow;rw [h1,mul_apply,mul_apply]
      have a5:t⁻¹ a=t a:=by simp [t]
      rw [a5,hn];simp [t]
  have o:oL x' g'=k:=by
    have p:(_w x' g').card=(_w (_f x) g.succ).card:=by
      refine card_bij (fun a _=>t a) ?_ ?_ ?_
      · intro a ha;rw [_k] at ha ⊢;rw [i] at ha;simpa [g',t] using ha
      · intro a1 _ a2 _ h;exact t.injective h
      · intro b hb;rw [_k] at hb
        refine ⟨t b,?_,by simp [t]⟩
        rw [_k,i];simpa [g',t] using hb
    rw [oL,p,← oL,_m,aa]
  have q:fullCycleType x'=k::ₘMultiset.replicate (d+(r+1) - k) 1:=by
    change fullCycleType (t*_f x*t)=_;rw [hfx',ag]
    have a6:Multiset.replicate (d+r - k) 1+{1}=Multiset.replicate (d+(r+1) - k) 1:=by rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
    rw [cons_add,a6]
  have s:fullCycleType y'=(s1+(r+1))::ₘb:=by
    rw [ah,ab] at hfy'
    have h1:fullCycleType y'+{s1+r}=(s1+(r+1))::ₘb+{s1+r}:=by
      rw [hfy',show s1+r+1=s1+(r+1) by omega]
      simp only [← singleton_add];abel
    exact add_right_cancel h1
  have a0:fullCycleType z'=(s2+(r+1))::ₘc:=by
    rw [ai,ac] at hfz'
    have h1:fullCycleType z'+{s2+r}=(s2+(r+1))::ₘc+{s2+r}:=by
      rw [hfz',show s2+r+1=s2+(r+1) by omega]
      simp only [← singleton_add];abel
    exact add_right_cancel h1
  have f:∀ e:Fin (d+r),x.SameCycle g (y e)→ x'.SameCycle g' (y' e.succ):=by
    intro e he;rw [i]
    have h1:t g'=g.succ:=by simp [g',t]
    have h2:t (y' e.succ)=(y e).succ:=by simp [y',t,_p]
    rw [h1,h2,_bN];exact he
  have a7:y'.SameCycle 0 u.succ:=⟨1,by simp [y',t,_x]⟩
  have a8:z'.SameCycle u.succ 0:=⟨1,by simp [z',t,_x]⟩
  refine ⟨x',y',z',g',u.succ,hxyz',htr',o,q,s,a0,
    by rw [(a3 u (SameCycle.refl _ _)).1,ab];omega,
    by rw [(a4 u (SameCycle.refl _ _)).1,ac];omega,?_,?_⟩
  · intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · rcases ad u with ⟨w,j,l⟩;exact ⟨w.succ,a7.trans ((_K y u u w).mpr j),f w l⟩
    · rcases ad e with ⟨w,j,l⟩;exact ⟨w.succ,(_K y u e w).mpr j,f w l⟩
  · intro v
    refine Fin.cases ?_ (fun e => ?_) v
    · rcases ae u with ⟨w,j,l⟩;exact ⟨w.succ,a8.symm.trans ((_o z u u w).mpr j),f w l⟩
    · rcases ae e with ⟨w,j,l⟩;exact ⟨w.succ,(_o z u e w).mpr j,f w l⟩
private lemma _aa {d m y0:ℕ} {b c:Multiset ℕ} (hm:1≤ m) (hmy:m< y0) (ao:b.card+c.card≤ d) (ht:_Z d b ((y0 - m)::ₘc)):_Z (d+m) (m::ₘb) (y0::ₘc):=by
 rcases ht with ⟨x,y,z,g,ac,au,ad,av,aw,ap,ax,aq⟩
 have a6:y0 - m ∈ fullCycleType z:=by rw [ap];exact mem_cons_self _ _
 rcases _d a6 with ⟨u0,ay⟩;rcases aq u0 with ⟨u,s,a⟩
 have k:oL z u=y0 - m:=by rw [← _a s,ay]
 have i:oL x (y u)=b.card+((y0 - m)::ₘc).card - 1:=by rw [← _a a,ad]
 rcases _b7 ac au u with ⟨t,ae,a0,af,a1,az,b0,ag,_,_,ah⟩;let x1:=_f x*swap (y u).succ (0:Fin (d+1));let y1:=_f y;let z1:=swap u.succ (0:Fin (d+1))*_f z;let g1:Fin (d+1):=g.succ
 have l:b.card+((y0 - m)::ₘc).card - 1=b.card+c.card:=by simp
 have o:oL x1 g1=b.card+c.card+1:=by have h:x1.SameCycle g1 (y u).succ:=(_o x (y u) g (y u)).mpr a;rw [_a h];have ar:¬ (_f x).SameCycle (y u).succ 0:=_b x (y u);have ho:=_N (_f x) ar;rw [_m,_C,i,l] at ho;exact ho
 have p:fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1:=by
  rw [av,i,l] at a0
  have h1:fullCycleType x1+{b.card+c.card} =
     ((b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1)+{b.card+c.card}:=by
    rw [a0]
    have a7:d+1 - (b.card+c.card+1)=d - (b.card+c.card):=by omega
    rw [a7];simp only [← singleton_add];abel
  exact add_right_cancel h1
 have q:fullCycleType y1=1::ₘb:=by rw [af,aw,add_comm,singleton_add]
 have r:fullCycleType z1=(y0 - m+1)::ₘc:=by
  rw [ap,k] at a1
  have h1:fullCycleType z1+{y0 - m}=(y0 - m+1)::ₘc+{y0 - m}:=by rw [a1];simp only [← singleton_add];abel
  exact add_right_cancel h1
 have j:x1.SameCycle g1 0:=by
  have h:x1.SameCycle g1 (y u).succ:=(_o x (y u) g (y u)).mpr a
  exact h.trans ⟨1,by simp [x1,_x]⟩
 have a8:∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
  intro v
  refine Fin.cases ?_ (fun e => ?_) v
  · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_x] using j⟩
  · rcases ax e with ⟨w,ai,aj⟩
    exact ⟨w.succ,(_bN y e w).mpr ai,
     by simpa [y1,_p] using (_o x (y u) g (y w)).mpr aj⟩
 have a9:∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w):=by
  intro v
  refine Fin.cases ?_ (fun e => ?_) v
  · exact ⟨0,SameCycle.refl _ _,by simpa [y1,_x] using j⟩
  · rcases aq e with ⟨w,ai,aj⟩
    exact ⟨w.succ,(_K z u e w).mpr ai,
     by simpa [y1,_p] using (_o x (y u) g (y w)).mpr aj⟩
 have n:∃ (x1 y1 z1:Perm (Fin (d+1))) (g1 u1:Fin (d+1)),
    x1*y1*z1=1∧Transitive x1 y1 z1 ∧
    oL x1 g1=b.card+c.card+1 ∧
    fullCycleType x1=(b.card+c.card+1)::ₘMultiset.replicate (d+1 - (b.card+c.card+1)) 1 ∧
    fullCycleType y1=1::ₘb∧fullCycleType z1=(y0 - m+1)::ₘc ∧
    oL y1 u1=1∧oL z1 u1=y0 - m+1 ∧
    (∀ v:Fin (d+1),∃ w:Fin (d+1),y1.SameCycle v w∧x1.SameCycle g1 (y1 w)) ∧
    (∀ v:Fin (d+1),∃ w:Fin (d+1),z1.SameCycle v w∧x1.SameCycle g1 (y1 w)) :=
  ⟨x1,y1,z1,g1,0,t,ae,o,p,q,r,az,by rw [b0,k],a8,a9⟩
 rcases _cE (m - 1) (by omega) n with
  ⟨xf,yf,zf,gf,_,a2,ak,a3,al,a4,a5,_,_,am,an⟩
 have aa:d+1+(m - 1)=d+m:=by omega
 have as:1+(m - 1)=m:=by omega
 have ab:y0 - m+1+(m - 1)=y0:=by omega
 have f:(m::ₘb).card+(y0::ₘc).card - 1=b.card+c.card+1:=by simp;omega
 rw [as] at a4;rw [ab] at a5
 exact _at aa ⟨xf,yf,zf,gf,a2,ak,by rw [f];exact a3,
  by rw [f];exact al,a4,a5,am,an⟩
private lemma _cI {d g:ℕ} {b c:Multiset ℕ} (_hd:1≤ d) (hg:1≤ g) (ht:_Z d b c):_Z (d*g) (b.map (g * ·)) (c.map (g * ·)):=by
 by_cases c8:g=1
 · subst c8;simp only [mul_one,one_mul,Multiset.map_id'];exact ht
 have hg2:2≤ g:=by omega
 rcases ht with ⟨x,y,z,gf,bi,ca,bz,c4,cb,cc,cd,ce⟩
 let z0:Fin g:=⟨0,by omega⟩
 let f:Fin g:=⟨g - 1,by omega⟩
 have ag:¬ (0< z0.val):=by change ¬ (0< 0);omega
 have o:¬ (f.val+1< g):=by change ¬ (g - 1+1< g);omega
 let Xp:Perm (Fin d × Fin g) :=
   { toFun:=fun p=>if p.2=z0 then (x p.1,z0) else p
     invFun:=fun p=>if p.2=z0 then (x⁻¹ p.1,z0) else p
     left_inv:=fun ⟨e,k⟩=>by by_cases hk:k=z0 <;> simp [hk]
     right_inv:=fun ⟨e,k⟩=>by by_cases hk:k=z0 <;> simp [hk] }
 let Yp:Perm (Fin d × Fin g) :=
   { toFun:=fun p=>if h:p.2.val+1< g then (p.1,⟨p.2.val+1,h⟩) else (y p.1,z0)
     invFun:=fun p=>if h:0< p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (y⁻¹ p.1,f)
     left_inv:=fun ⟨e,k⟩=>by
       dsimp only
       by_cases hk:k.val+1< g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have bj:k=f:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg ag,_T,bj]
     right_inv:=fun ⟨e,k⟩=>by
       dsimp only
       by_cases hk:0< k.val
       · have b9:k.val - 1+1< g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos b9];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have ba:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg o,_E,ba] }
 let Zp:Perm (Fin d × Fin g) :=
   { toFun:=fun p=>if h:0< p.2.val then (p.1,⟨p.2.val - 1,by omega⟩) else (z p.1,f)
     invFun:=fun p=>if h:p.2.val+1< g then (p.1,⟨p.2.val+1,h⟩) else (z⁻¹ p.1,z0)
     left_inv:=fun ⟨e,k⟩=>by
       dsimp only
       by_cases hk:0< k.val
       · have b9:k.val - 1+1< g:=by omega
         rw [dif_pos hk];dsimp only;rw [dif_pos b9];exact Prod.ext rfl (Fin.ext (Nat.sub_add_cancel hk))
       · have ba:k=z0:=Fin.ext (by change k.val=0;omega)
         rw [dif_neg hk];dsimp only;rw [dif_neg o,_T,ba]
     right_inv:=fun ⟨e,k⟩=>by
       dsimp only
       by_cases hk:k.val+1< g
       · rw [dif_pos hk];dsimp only;rw [dif_pos (Nat.add_pos_right k.val zero_lt_one)];exact Prod.ext rfl (Fin.ext (Nat.add_sub_cancel k.val 1))
       · have bj:k=f:=Fin.ext (by change k.val=g - 1;omega)
         rw [dif_neg hk];dsimp only
         rw [dif_neg ag,_E,bj] }
 have bk:Xp*Yp*Zp=1:=by
   apply Equiv.ext;rintro ⟨e,k⟩;change Xp (Yp (Zp (e,k)))=(e,k)
   by_cases hk:0< k.val
   · have ah:Zp (e,k)=(e,⟨k.val - 1,by omega⟩):=by simp [Zp,hk]
     have b9:k.val - 1+1< g:=by omega
     have bl:(⟨k.val - 1+1,b9⟩:Fin g)=k:=Fin.ext (by change k.val - 1+1=k.val;omega)
     have ai:Yp (e,⟨k.val - 1,by omega⟩)=(e,k):=by change (if h:k.val - 1+1< g then (e,⟨k.val - 1+1,h⟩) else (y e,z0))=(e,k);rw [dif_pos b9,bl]
     have bm:k≠ z0:=fun h=>by have:=congrArg Fin.val h;change k.val=0 at this;omega
     have aj:Xp (e,k)=(e,k):=by simp [Xp,bm]
     rw [ah,ai,aj]
   · have ba:k=z0:=Fin.ext (by change k.val=0;omega)
     have ah:Zp (e,k)=(z e,f):=by simp [Zp,hk]
     have ai:Yp (z e,f)=(y (z e),z0):=by change (if h:f.val+1< g then (z e,⟨f.val+1,h⟩) else (y (z e),z0))=_;rw [dif_neg o]
     have aj:Xp (y (z e),z0)=(x (y (z e)),z0):=by simp [Xp]
     have b0:x (y (z e))=e:=by have:=congrArg (fun p:Perm (Fin d)=>p e) bi;simpa [mul_apply] using this
     rw [ah,ai,aj,b0,ba]
 have a5:∀ (e:Fin d) (j:ℕ) (hj:j< g),(Yp ^ j) (e,z0)=(e,⟨j,hj⟩):=by
   intro e j
   induction j with
   | zero=>intro _;simp [z0]
   | succ j ih =>
     intro hj
     rw [pow_succ',mul_apply,ih (by omega)]
     simp only [Yp,Equiv.coe_fn_mk,hj,↓reduceDIte]
 have ak:∀ e:Fin d,(Yp ^ g) (e,z0)=(y e,z0):=by
   intro e
   have b1:Yp ^ g=Yp*Yp ^ (g - 1):=by rw [← pow_succ',Nat.sub_add_cancel hg]
   rw [b1,mul_apply,a5 e (g - 1) (by omega)]
   have bn:¬ (g - 1+1< g):=by omega
   simp only [Yp,Equiv.coe_fn_mk,bn,↓reduceDIte]
 have al:∀ (e:Fin d) (n : ℤ),(Yp ^ (n*(g : ℤ))) (e,z0)=((y ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero=>simp
   | succ n ih =>
     have h1:((n : ℤ)+1)*(g : ℤ)=(g : ℤ)+(n : ℤ)*(g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,mul_apply,ih,h2,zpow_add,zpow_one,mul_apply,zpow_natCast];exact ak ((y ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1)*(g : ℤ) = -(g : ℤ)+(-(n : ℤ))*(g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,mul_apply,ih,h2,zpow_add,zpow_neg_one,mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,ak,_E]
 have a0:∀ (e:Fin d) (j:ℕ),j< g→(Zp ^ j) (e,f)=(e,⟨g - 1 - j,by omega⟩):=by
   intro e j
   induction j with
   | zero=>intro _;simp [f]
   | succ j ih =>
     intro hj
     rw [pow_succ',mul_apply,ih (by omega)]
     have bo:0< g - 1 - j:=by omega
     simp only [Zp,Equiv.coe_fn_mk,bo,↓reduceDIte]
     exact Prod.ext rfl (Fin.ext (by change g - 1 - j - 1=g - 1 - (j+1);omega))
 have am:∀ e:Fin d,(Zp ^ g) (e,z0)=(z e,z0):=by
   intro e
   have b1:Zp ^ g=Zp ^ (g - 1)*Zp:=by rw [← pow_succ,Nat.sub_add_cancel hg]
   rw [b1,mul_apply]
   have au:Zp (e,z0)=(z e,f):=by simp only [Zp,Equiv.coe_fn_mk,ag,↓reduceDIte]
   rw [au,a0 (z e) (g - 1) (by omega)]
   exact Prod.ext rfl (Fin.ext (by change g - 1 - (g - 1)=0;omega))
 have an:∀ (e:Fin d) (n : ℤ),(Zp ^ (n*(g : ℤ))) (e,z0)=((z ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero=>simp
   | succ n ih =>
     have h1:((n : ℤ)+1)*(g : ℤ)=(g : ℤ)+(n : ℤ)*(g : ℤ):=by ring
     have h2:(n : ℤ)+1=1+(n : ℤ):=by ring
     rw [h1,zpow_add,mul_apply,ih,h2,zpow_add,zpow_one,mul_apply,zpow_natCast];exact am ((z ^ (n : ℤ)) e)
   | pred n ih =>
     have h1:(-(n : ℤ) - 1)*(g : ℤ) = -(g : ℤ)+(-(n : ℤ))*(g : ℤ):=by ring
     have h2 : -(n : ℤ) - 1 = -1 + -(n : ℤ):=by ring
     rw [h1,zpow_add,mul_apply,ih,h2,zpow_add,zpow_neg_one,mul_apply,zpow_neg];rw [Perm.inv_eq_iff_eq,zpow_natCast,am,_E]
 have a3:∀ (e:Fin d) (k:Fin g),Yp.SameCycle (e,z0) (e,k):=fun e k =>
   ⟨k.val,by simpa using a5 e k.val k.isLt⟩
 have aa:∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,f) (e,k):=fun e k =>
   ⟨((g - 1 - k.val:ℕ) : ℤ),by
     rw [zpow_natCast]
     have h:=a0 e (g - 1 - k.val) (by omega)
     have bp:(⟨g - 1 - (g - 1 - k.val),by omega⟩:Fin g)=k:=Fin.ext (by change g - 1 - (g - 1 - k.val)=k.val;omega)
     simpa [bp] using h⟩
 have a6:∀ (e1 e2:Fin d) (k1 k2:Fin g),Yp.SameCycle (e1,k1) (e2,k2)↔y.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have b2:Yp.SameCycle (e1,k1) (e2,k2)↔Yp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h=>(a3 e1 k1).trans (h.trans (a3 e2 k2).symm), fun h=>(a3 e1 k1).symm.trans (h.trans (a3 e2 k2))⟩
   rw [b2];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have ao:m=r+q*(g : ℤ):=by have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have c3:0≤ r:=Int.emod_nonneg m (by positivity)
     have c5:r< (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [ao,zpow_add,mul_apply,al] at hm;have c6:r=(r.toNat : ℤ):=(Int.toNat_of_nonneg c3).symm
     rw [c6,zpow_natCast,a5 ((y ^ q) e1) r.toNat (by omega)] at hm
     have h1:(y ^ q) e1=e2:=congrArg Prod.fst hm;exact ⟨q,h1⟩
   · rintro ⟨n,hn⟩
     exact ⟨n*(g : ℤ),by rw [al,hn]⟩
 have a7:∀ (e1 e2:Fin d) (k1 k2:Fin g),Zp.SameCycle (e1,k1) (e2,k2)↔z.SameCycle e1 e2:=by
   intro e1 e2 k1 k2
   have av:∀ (e:Fin d) (k:Fin g),Zp.SameCycle (e,z0) (e,k):=fun e k =>
     (aa e z0).symm.trans (aa e k)
   have b2:Zp.SameCycle (e1,k1) (e2,k2)↔Zp.SameCycle (e1,z0) (e2,z0) :=
     ⟨fun h=>(av e1 k1).trans (h.trans (av e2 k2).symm), fun h=>(av e1 k1).symm.trans (h.trans (av e2 k2))⟩
   rw [b2];constructor
   · rintro ⟨m,hm⟩
     let q : ℤ := m / (g : ℤ);let r : ℤ := m % (g : ℤ)
     have ao:m=r+q*(g : ℤ):=by have:=Int.emod_add_mul_ediv m (g : ℤ);linarith
     have c3:0≤ r:=Int.emod_nonneg m (by positivity)
     have c5:r< (g : ℤ):=Int.emod_lt_of_pos m (by positivity)
     rw [ao,zpow_add,mul_apply,an] at hm
     by_cases ax:r=0
     · rw [ax,zpow_zero,Perm.coe_one,id_eq] at hm;exact ⟨q,congrArg Prod.fst hm⟩
     · have c7:r=(r.toNat - 1:ℕ)+1:=by omega
       have bb:r.toNat - 1< g:=by omega
       rw [c7,zpow_add_one,mul_apply] at hm
       have bq:Zp ((z ^ q) e1,z0)=(z ((z ^ q) e1),f):=by simp [Zp,z0]
       rw [bq,zpow_natCast,a0 (z ((z ^ q) e1)) (r.toNat - 1) bb] at hm;have h2:=congrArg (fun p:Fin d × Fin g=>p.2.val) hm;simp [z0] at h2;omega
   · rintro ⟨n,hn⟩
     exact ⟨n*(g : ℤ),by rw [an,hn]⟩
 have ae:∀ (e:Fin d) (n : ℤ),(Xp ^ n) (e,z0)=((x ^ n) e,z0):=by
   intro e n
   induction n using Int.induction_on with
   | zero=>simp
   | succ n ih =>
     rw [show (n : ℤ)+1=1+(n : ℤ) by ring,zpow_add,zpow_one,mul_apply,ih,
       zpow_add,zpow_one,mul_apply]
     simp [Xp]
   | pred n ih =>
     rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by ring,zpow_add,zpow_neg_one,mul_apply,ih,
       zpow_add,zpow_neg_one,mul_apply]
     rw [Perm.inv_eq_iff_eq];simp [Xp]
 have a4:∀ (e1 e2:Fin d) (k:Fin g),Xp.SameCycle (e1,z0) (e2,k)↔k=z0∧x.SameCycle e1 e2:=by
   intro e1 e2 k;constructor
   · rintro ⟨n,hn⟩;rw [ae] at hn
     exact ⟨(congrArg Prod.snd hn).symm,⟨n,congrArg Prod.fst hn⟩⟩
   · rintro ⟨rfl,⟨n,hn⟩⟩;exact ⟨n,by rw [ae,hn]⟩
 have aw:∀ (e:Fin d) (k:Fin g),k≠ z0→ Xp (e,k)=(e,k):=fun e k hk=>by simp [Xp,hk]
 let φ : Fin d × Fin g ≃ Fin (d*g):=finProdFinEquiv
 let Φ : Perm (Fin d × Fin g) ≃* Perm (Fin (d*g)) :=
   MulEquiv.mk φ.permCongr (fun a b=>by apply Equiv.ext;intro u;simp [Equiv.permCongr_apply])
 have hΦ_apply:∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),Φ P (φ u) = φ (P u):=fun P u=>by
   simp [Φ,Equiv.permCongr_apply]
 let X := Φ Xp;let Y := Φ Yp;let Z := Φ Zp
 have ay:X*Y*Z=1:=by change Φ Xp * Φ Yp * Φ Zp=1;rw [← map_mul,← map_mul,bk,map_one]
 have br:Transitive X Y Z:=by
   rw [_B ay];have b3:=(_B bi).mp ca;let G:=Subgroup.closure ({Y,Z}:Set (Perm (Fin (d*g))))
   have ap:Y ∈ G:=subset_closure (by simp)
   have b4:Z ∈ G:=subset_closure (by simp)
   have af:∀ (e:Fin d) (k:Fin g),∃ p ∈ G,p (φ (e,z0)) = φ (e,k):=fun e k =>
     ⟨Y ^ k.val,G.pow_mem ap _,by
       change (Φ Yp ^ k.val) (φ (e,z0)) = φ (e,k)
       rw [← map_pow,hΦ_apply,a5 e k.val k.isLt]⟩
   have aq:∀ p0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ e:Fin d,∃ p ∈ G,p (φ (e,z0)) = φ (p0 e,z0):=by
     intro p0 bx
     induction bx using closure_induction with
     | mem s hs =>
       intro e;rcases hs with rfl|rfl
       · exact ⟨Y ^ g,G.pow_mem ap _,by
           change (Φ Yp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,ak]⟩
       · exact ⟨Z ^ g,G.pow_mem b4 _,by
           change (Φ Zp ^ g) (φ (e,z0))=_
           rw [← map_pow,hΦ_apply,am]⟩
     | one=>intro e;exact ⟨1,G.one_mem,rfl⟩
     | mul a b _ _ iha ihb =>
       intro e;rcases ihb e with ⟨pb,cf,hb⟩;rcases iha (b e) with ⟨pa,c0,ha⟩
       exact ⟨pa*pb,G.mul_mem c0 cf,by rw [mul_apply,hb,ha];rfl⟩
     | inv a _ iha =>
       intro e;rcases iha (a⁻¹ e) with ⟨pa,c0,ha⟩;refine ⟨pa⁻¹,G.inv_mem c0,?_⟩;rw [Perm.inv_eq_iff_eq];simpa using ha.symm
   intro i j;rcases φ.surjective i with ⟨⟨ei,ki⟩,rfl⟩;rcases φ.surjective j with ⟨⟨ej,kj⟩,rfl⟩;rcases af ei ki with ⟨p1,cg,h1⟩;rcases b3 ei ej with ⟨p0,bx,h0⟩;rcases aq p0 bx ei with ⟨p2,ch,h2⟩;rcases af ej kj with ⟨p3,ci,h3⟩;refine ⟨p3*p2*p1⁻¹,G.mul_mem (G.mul_mem ci ch) (G.inv_mem cg),?_⟩;rw [mul_apply,mul_apply,Perm.inv_eq_iff_eq.mpr h1.symm,h2,h0,h3]
 have l:∀ (P:Perm (Fin d × Fin g)) (u v:Fin d × Fin g),
     (Φ P).SameCycle (φ u) (φ v)↔P.SameCycle u v:=by
   intro P u v;constructor
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply] at hn;exact φ.injective hn
   · rintro ⟨n,hn⟩;refine ⟨n,?_⟩
     rw [← map_zpow,hΦ_apply,hn]
 have t:∀ (P:Perm (Fin d × Fin g)) (u:Fin d × Fin g),
     oL (Φ P) (φ u)=oL P u:=by
   intro P u;simp only [oL];refine card_bij (fun a _ => φ.symm a) ?_ ?_ ?_
   · intro a ha;rw [_k] at ha ⊢
     have:=(l P u (φ.symm a)).mp (by simpa using ha);exact this
   · intro a1 _ a2 _ h;exact φ.symm.injective h
   · intro v hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [_k,l];exact _k.mp hv
 have bc:∀ (e:Fin d) (k:Fin g),oL Yp (e,k)=g*oL y e:=by
   intro e k
   have b5:_w Yp (e,k)=_w y e ×ˢ Finset.univ:=by ext ⟨e',k'⟩;simp [_k,a6]
   rw [oL,b5,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have bd:∀ (e:Fin d) (k:Fin g),oL Zp (e,k)=g*oL z e:=by
   intro e k
   have b5:_w Zp (e,k)=_w z e ×ˢ Finset.univ:=by ext ⟨e',k'⟩;simp [_k,a7]
   rw [oL,b5,card_product,card_univ,Fintype.card_fin,mul_comm,← oL]
 have ac:∀ e:Fin d,oL Xp (e,z0)=oL x e:=by
   intro e;simp only [oL];refine card_bij (fun p _=>p.1) ?_ ?_ ?_
   · intro ⟨e',k'⟩ h;rw [_k,a4] at h;exact _k.mpr h.2
   · intro ⟨e1,k1⟩ h1 ⟨e2,k2⟩ h2 bp;rw [_k,a4] at h1 h2;exact Prod.ext bp (h1.1.trans h2.1.symm)
   · intro e' c9;exact ⟨(e',z0),_k.mpr ((a4 e e' z0).mpr ⟨rfl,_k.mp c9⟩),rfl⟩
 have ar:∀ (e:Fin d) (k:Fin g),k≠ z0→ oL Xp (e,k)=1:=fun e k hk =>
   (_s Xp (e,k)).mpr (aw e k hk)
 have ab:∀ (P:Perm (Fin d × Fin g)) (p:Perm (Fin d)),
     (∀ e k,oL P (e,k)=g*oL p e) →
     fullCycleType (Φ P)=(fullCycleType p).map (g * ·):=by
   intro P p az
   classical
   ext m
   by_cases bh:m=0
   · subst bh
     have h1:(fullCycleType (Φ P)).count 0=0:=count_eq_zero.mpr (fun h=>by
       rcases _d h with ⟨u,hu⟩;exact (_cT _ u).ne' hu)
     have h2:((fullCycleType p).map (g * ·)).count 0=0:=count_eq_zero.mpr (fun h=>by
       rcases Multiset.mem_map.mp h with ⟨q,hq,h0⟩;rcases _d hq with ⟨u,hu⟩;have b6:0< q:=hu ▸ _cT p u
       exact (Nat.mul_pos (by omega:0< g) b6).ne' h0)
     rw [h1,h2]
   have ad:0< m:=Nat.pos_of_ne_zero bh;apply Nat.eq_of_mul_eq_mul_left ad;rw [_Y]
   have a8:(Finset.univ.filter (fun u:Fin (d*g)=>oL (Φ P) u=m)).card =
       (Finset.univ.filter (fun u:Fin d × Fin g=>g*oL p u.1=m)).card:=by
     refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
     · intro u hu;rw [mem_filter] at hu ⊢;refine ⟨mem_univ _,?_⟩;have h1:=az (φ.symm u).1 (φ.symm u).2;rw [Prod.mk.eta] at h1;rw [← h1,← t,Equiv.apply_symm_apply];exact hu.2
     · intro u1 _ u2 _ h;exact φ.symm.injective h
     · intro v hv;rw [mem_filter] at hv;refine ⟨φ v,?_,φ.symm_apply_apply v⟩;rw [mem_filter];refine ⟨mem_univ _,?_⟩;rw [t,az];exact hv.2
   rw [a8]
   by_cases b8:g ∣ m
   · rcases b8 with ⟨q,rfl⟩
     have as:Finset.univ.filter (fun u:Fin d × Fin g=>g*oL p u.1=g*q) =
         (Finset.univ.filter (fun e:Fin d=>oL p e=q)) ×ˢ Finset.univ:=by
       ext ⟨e,k⟩;simp [Nat.mul_right_inj (by omega:g≠0)]
     rw [as,card_product,card_univ,Fintype.card_fin,← _Y]
     have bs:((fullCycleType p).map (g * ·)).count (g*q)=(fullCycleType p).count q:=by
       rw [Multiset.count_map_eq_count' (fun a=>g*a) (fullCycleType p)
         (fun a b h=>Nat.eq_of_mul_eq_mul_left (by omega) h) q]
     rw [bs];ring
   · have bt:Finset.univ.filter (fun u:Fin d × Fin g=>g*oL p u.1=m) = ∅ := by rw [Finset.filter_eq_empty_iff];intro ⟨e,k⟩ _ h;exact b8 ⟨oL p e,h.symm⟩
     have be:((fullCycleType p).map (g * ·)).count m=0:=count_eq_zero.mpr (fun h=>by
       rcases Multiset.mem_map.mp h with ⟨q,_,hq⟩;exact b8 ⟨q,hq.symm⟩)
     rw [bt,Finset.card_empty,be,mul_zero]
 have bu:fullCycleType X=(b.card+c.card - 1)::ₘMultiset.replicate (d*g - (b.card+c.card - 1)) 1:=by
   classical
   have b7:fullCycleType X=fullCycleType x+Multiset.replicate (d*(g - 1)) 1:=by
     ext m
     by_cases bh:m=0
     · subst bh
       have h1:(fullCycleType X).count 0=0:=count_eq_zero.mpr (fun h=>by
         rcases _d h with ⟨u,hu⟩;exact (_cT _ u).ne' hu)
       have h2:(fullCycleType x+Multiset.replicate (d*(g - 1)) 1).count 0=0:=by
         simp only [count_add,count_replicate,one_ne_zero,↓reduceIte,add_zero]
         exact count_eq_zero.mpr (fun h=>by
           rcases _d h with ⟨u,hu⟩;exact (_cT _ u).ne' hu)
       rw [h1,h2]
     have ad:0< m:=Nat.pos_of_ne_zero bh;apply Nat.eq_of_mul_eq_mul_left ad;rw [_Y,count_add,mul_add,_Y]
     have a8:(Finset.univ.filter (fun u:Fin (d*g)=>oL X u=m)).card =
         (Finset.univ.filter (fun u:Fin d × Fin g=>oL Xp u=m)).card:=by
       refine card_bij (fun u _ => φ.symm u) ?_ ?_ ?_
       · intro u hu;rw [mem_filter] at hu ⊢
         exact ⟨mem_univ _,by rw [← t];simpa using hu.2⟩
       · intro u1 _ u2 _ h;exact φ.symm.injective h
       · intro v hv;rw [mem_filter] at hv
         exact ⟨φ v,mem_filter.mpr ⟨mem_univ _,by rw [t];exact hv.2⟩,φ.symm_apply_apply v⟩
     rw [a8]
     by_cases bw:m=1
     · subst bw
       have bf:Finset.univ.filter (fun u:Fin d × Fin g=>oL Xp u=1) =
           ((Finset.univ.filter (fun e:Fin d=>oL x e=1)) ×ˢ ({z0}:Finset (Fin g))) ∪
           (Finset.univ ×ˢ (Finset.univ.erase z0)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,mem_union,Finset.mem_product, Finset.mem_singleton,Finset.mem_erase]
         by_cases hk:k=z0
         · subst hk;simp [ac]
         · simp [hk,ar e k hk]
       rw [bf,Finset.card_union_of_disjoint,card_product,card_product, Finset.card_singleton,mul_one,card_univ,Fintype.card_fin, Finset.card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin, count_replicate_self,one_mul]
       rw [Finset.disjoint_left];intro ⟨e,k⟩ h1 h2;simp only [Finset.mem_product,Finset.mem_singleton,Finset.mem_erase] at h1 h2;exact h2.2.1 h1.2
     · have as:Finset.univ.filter (fun u:Fin d × Fin g=>oL Xp u=m) =
           (Finset.univ.filter (fun e:Fin d=>oL x e=m)) ×ˢ ({z0}:Finset (Fin g)):=by
         ext ⟨e,k⟩
         simp only [mem_filter,mem_univ,true_and,Finset.mem_product,Finset.mem_singleton]
         by_cases hk:k=z0
         · subst hk;simp [ac]
         · simp [hk,ar e k hk,Ne.symm bw]
       rw [as,card_product,Finset.card_singleton,mul_one,count_replicate, if_neg (Ne.symm bw),mul_zero,add_zero]
   rw [b7,c4,cons_add,← replicate_add]
   congr 1
   have hkd:b.card+c.card - 1≤ d:=by
     have h1:=congrArg Multiset.sum c4
     have bg:(fullCycleType x).sum=d:=by simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];have:=_aQ x;omega
     rw [bg] at h1;simp only [sum_cons,sum_replicate,smul_eq_mul,mul_one] at h1;omega
   have:d - (b.card+c.card - 1)+d*(g - 1)=d*g - (b.card+c.card - 1):=by
     have hdg:d+d*(g - 1)=d*g:=by
       calc d+d*(g - 1)=d*1+d*(g - 1):=by ring
         _=d*(1+(g - 1)):=by rw [← Nat.mul_add]
         _=d*g:=by congr 1;omega
     omega
   rw [this]
 have a9:(b.map (g * ·)).card+(c.map (g * ·)).card - 1=b.card+c.card - 1:=by simp
 refine ⟨X,Y,Z,φ (gf,z0),ay,br,?_,?_,?_,?_,?_,?_⟩
 · rw [a9,t,ac,bz]
 · rw [a9];exact bu
 · rw [← cb];exact ab Yp y bc
 · rw [← cc];exact ab Zp z bd
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases cd e with ⟨w,c1,c2⟩;refine ⟨φ (w,f),(l Yp _ _).mpr ((a6 e w k f).mpr c1),?_⟩
   have bv:Y (φ (w,f)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:f.val+1< g then (w,⟨f.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg o]
   rw [bv,l,a4];exact ⟨rfl,c2⟩
 · intro u;rcases φ.surjective u with ⟨⟨e,k⟩,rfl⟩;rcases ce e with ⟨w,c1,c2⟩;refine ⟨φ (w,f),(l Zp _ _).mpr ((a7 e w k f).mpr c1),?_⟩
   have bv:Y (φ (w,f)) = φ (y w,z0):=by
     rw [show Y = Φ Yp from rfl,hΦ_apply]
     congr 1
     change (if h:f.val+1< g then (w,⟨f.val+1,h⟩) else (y w,z0))=(y w,z0);rw [dif_neg o]
   rw [bv,l,a4];exact ⟨rfl,c2⟩
private lemma _b1 {d xb yc:ℕ} {b c:Multiset ℕ} (hb3:3≤ b.card) (hc3:3≤ c.card) (r:∀ x ∈ b,0< x) (q:∀ x ∈ c,0< x) (a5:b.sum=d) (a6:c.sum=d) (b4:(b+c).gcd=1) (b8:b.card+c.card - 1≤ d) (s:xb ∈ b) (ag:∀ y ∈ b,xb≤ y) (a7:∀ y ∈ c,xb≤ y) (f:yc ∈ c) (a8:xb< yc):∃ y ∈ c,xb< y∧((b.erase xb)+((y - xb)::ₘ(c.erase y))).gcd*(b.card+c.card - 2)≤ d - xb:=by
 set a:=b.erase xb
 have a1:a.sum=d - xb:=by have:=congrArg Multiset.sum (cons_erase s);rw [a5,sum_cons] at this;dsimp only [a];omega
 have t:a.card=b.card - 1:=card_erase_of_mem s;set c1:=(yc - xb)::ₘ(c.erase yc);set g1:=(a+c1).gcd
 by_cases h1:g1*(b.card+c.card - 2)≤ d - xb
 · exact ⟨yc,f,a8,h1⟩
 · have ap:xb≤ d+2 - (b.card+c.card) :=
     _aP (by omega) (by omega) a5 a6 b8 ag a7
   have aq:2≤ g1:=by
     have ar:0< g1:=_ao (by simp [c1]) (fun z hz=>by
      rcases mem_add.mp hz with h|h
      · exact r z (mem_of_mem_erase h)
      · rcases mem_cons.mp h with rfl|h'
        · omega
        · exact q z (mem_of_mem_erase h'))
     by_contra hlt;have ah:g1=1:=by omega
     rw [ah,one_mul] at h1;omega
   have a9:c.erase yc≠0:=by intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem f] at this;simp at this;omega
   rcases exists_mem_of_ne_zero a9 with ⟨y2,k⟩;have u:y2 ∈ c:=mem_of_mem_erase k;have g:∀ z ∈ a,g1 ∣ z:=fun z hz=>gcd_dvd (mem_add.mpr (Or.inl hz))
   have e:∀ z ∈ c.erase yc,g1 ∣ z:=fun z hz =>
     gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
   have j:g1 ∣ yc - xb:=gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _)))
   have n:¬ g1 ∣ xb:=by
     intro b3
     have as:g1 ∣ yc:=by
      have:yc=(yc - xb)+xb:=by omega
      rw [this];exact Nat.dvd_add j b3
     have aa:∀ z ∈ b+c,g1 ∣ z:=by
      intro z hz;rcases mem_add.mp hz with h|h
      · by_cases an:z=xb;rwa [an];exact g z ((mem_erase_of_ne an).mpr h)
      · by_cases ao:z=yc;rwa [ao];exact e z ((mem_erase_of_ne ao).mpr h)
     have ae:g1 ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr aa
     rw [b4] at ae;have:=le_of_dvd (by decide) ae;omega
   have a2:xb< y2:=by have hle2:xb≤ y2:=a7 y2 u;have hne2:y2≠ xb:=fun h=>n (h ▸ e y2 k);omega
   set c2:=(y2 - xb)::ₘ(c.erase y2);set g2:=(a+c2).gcd
   by_cases h2:g2*(b.card+c.card - 2)≤ d - xb
   · exact ⟨y2,u,a2,h2⟩
   · exfalso
     have au:2≤ g2:=by
      have av:0< g2:=_ao (by simp [c2]) (fun z hz=>by
        rcases mem_add.mp hz with h|h
        · exact r z (mem_of_mem_erase h)
        · rcases mem_cons.mp h with rfl|h'
          · omega
          · exact q z (mem_of_mem_erase h'))
      by_contra hlt;have ai:g2=1:=by omega
      rw [ai,one_mul] at h2;omega
     have o:∀ z ∈ a,g2 ∣ z:=fun z hz=>gcd_dvd (mem_add.mpr (Or.inl hz))
     have m:∀ z ∈ c.erase y2,g2 ∣ z:=fun z hz =>
      gcd_dvd (mem_add.mpr (Or.inr (mem_cons_of_mem hz)))
     have a3:Nat.Coprime g1 g2:=by
      rw [Nat.Coprime];apply Nat.eq_one_of_dvd_one;set p:=Nat.gcd g1 g2;have ay:p ∣ g1:=Nat.gcd_dvd_left g1 g2;have b9:p ∣ g2:=Nat.gcd_dvd_right g1 g2;have aj:p ∣ yc:=dvd_trans b9 (m yc (_cP f k))
      have b5:p ∣ xb:=by
        have az:p ∣ yc - xb:=dvd_trans ay j
        have:xb=yc - (yc - xb):=by omega
        rw [this];exact Nat.dvd_sub aj az
      have aa:∀ z ∈ b+c,p ∣ z:=by
        intro z hz;rcases mem_add.mp hz with h|h
        · by_cases an:z=xb;rwa [an];exact dvd_trans ay (g z ((mem_erase_of_ne an).mpr h))
        · by_cases ao:z=yc;rwa [ao];exact dvd_trans ay (e z ((mem_erase_of_ne ao).mpr h))
      rw [← b4];exact Multiset.dvd_gcd.mpr aa
     have ab:a.card*(g1*g2)≤ a.sum:=by apply _e;intro z hz;exact le_of_dvd (r z (mem_of_mem_erase hz)) (a3.mul_dvd_of_dvd_of_dvd (g z hz) (o z hz))
     set l:=(c.erase yc).erase y2
     have v:l.card=c.card - 2:=by dsimp only [l];rw [card_erase_of_mem k,card_erase_of_mem f];simp only [Nat.pred_eq_sub_one];omega
     have ac:l.card*(g1*g2)≤ l.sum:=by
      apply _e;intro z hz;have b6:z ∈ c.erase yc:=mem_of_mem_erase hz;have ba:z ∈ c:=mem_of_mem_erase b6
      have bb:z ∈ c.erase y2:=by
        have ae:=cons_erase k;have b0:=cons_erase f
        have bc:c=y2::ₘyc::ₘl:=by rw [← b0,← ae,cons_swap]
        have bd:c.erase y2=yc::ₘl:=by rw [bc,Multiset.erase_cons_head]
        rw [bd];exact mem_cons_of_mem hz
      exact le_of_dvd (q z ba) (a3.mul_dvd_of_dvd_of_dvd (e z b6) (m z bb))
     have ad:l.sum+2≤ d - xb:=by have ae:=congrArg Multiset.sum (cons_erase k);have b0:=congrArg Multiset.sum (cons_erase f);rw [a6,sum_cons] at b0;rw [sum_cons] at ae;have aw:=q yc f;dsimp only [l];omega
     have af:(b.card+c.card - 3)*(g1*g2)+2≤2*(d - xb):=by
      have hA:(b.card - 1)*(g1*g2)≤ d - xb:=by rwa [t,a1] at ab
      have hB:(c.card - 2)*(g1*g2)+2≤ d - xb:=by rw [v] at ac;omega
      have hC:(b.card+c.card - 3)*(g1*g2)=(b.card - 1)*(g1*g2)+(c.card - 2)*(g1*g2):=by rw [← Nat.add_mul];congr 1;omega
      omega
     have b7:g1≠ g2:=by
      intro be
      have:g1 ∣ Nat.gcd g1 g1:=by rw [Nat.gcd_self]
      rw [Nat.Coprime,← be] at a3;rw [a3] at this
      have:=le_of_dvd (by decide) this;omega
     set mn:=min g1 g2
     have ax:0< mn:=by omega
     have b1:3*mn≤ g1*g2:=by
      by_cases a0:g1≤ g2
      · have i:mn=g1:=min_eq_left a0
        have ak:3≤ g2:=by omega
        rw [i,mul_comm 3 g1];exact mul_le_mul_left g1 ak
      · have i:mn=g2:=min_eq_right (le_of_not_ge a0)
        have al:3≤ g1:=by omega
        rw [i];exact Nat.mul_le_mul_right g2 al
     have b2:d - xb< mn*(b.card+c.card - 2):=by
      by_cases a0:g1≤ g2
      · have i:mn=g1:=min_eq_left a0;rw [i];omega
      · have i:mn=g2:=min_eq_right (le_of_not_ge a0);rw [i];omega
     have a4:3*mn*(b.card+c.card - 3)< 2*mn*(b.card+c.card - 2):=by
      have hL:(b.card+c.card - 3)*(3*mn)≤(b.card+c.card - 3)*(g1*g2) :=
        mul_le_mul_left _ b1
      have hL':3*mn*(b.card+c.card - 3)=(b.card+c.card - 3)*(3*mn):=by ring
      have hR':2*mn*(b.card+c.card - 2)=2*(mn*(b.card+c.card - 2)):=by ring
      omega
     have w:mn*(3*(b.card+c.card - 3))< mn*(2*(b.card+c.card - 2)):=by
      calc mn*(3*(b.card+c.card - 3))=3*mn*(b.card+c.card - 3):=by ring
        _< 2*mn*(b.card+c.card - 2):=a4
        _=mn*(2*(b.card+c.card - 2)):=by ring
     have am:3*(b.card+c.card - 3)< 2*(b.card+c.card - 2) :=
      Nat.lt_of_mul_lt_mul_left w
     omega
private lemma _L (n:ℕ):∀ {d:ℕ} {b c:Multiset ℕ}, b.card+c.card=n→ b≠0→ c≠0→(∀ x ∈ b,0< x)→(∀ x ∈ c,0< x)→ b.sum=d→ c.sum=d→(b+c).gcd*(b.card+c.card - 1)≤ d→ _Z d b c:=by
 induction n using Nat.strong_induction_on with
 | h n ih =>
  have c4:∀ {d:ℕ} {b c:Multiset ℕ},
     b.card+c.card=n →
     b≠0→ c≠0 →
     (∀ x ∈ b,0< x)→(∀ x ∈ c,0< x) →
     b.sum=d→ c.sum=d →
     (b+c).gcd=1→ b.card+c.card - 1≤ d →
     _Z d b c:=by
   intro d b c hn bx ci o a0 r t bz df;have cj:1≤ b.card:=card_pos.mpr bx;have ck:1≤ c.card:=card_pos.mpr ci
   by_cases e5:b.card=1
   · rcases card_eq_one.mp e5 with ⟨bv,rfl⟩
     have hbv:bv=d:=by simpa using r
     subst bv
     have dv:1+c.card=n:=by simpa using hn
     by_cases dc:c.card=1
     · rcases card_eq_one.mp dc with ⟨cv,rfl⟩
       have dw:cv=d:=by simpa using t
       subst cv
       have dx:d=1:=by
         have cl:d ∣ ({d}+{d}:Multiset ℕ).gcd:=Multiset.dvd_gcd.mpr (fun x hx=>by
           simp only [mem_add,mem_singleton] at hx
           rcases hx with rfl|rfl <;> exact dvd_refl _)
         rw [bz] at cl
         have b6:0< d:=o d (by simp)
         have:=le_of_dvd (by decide) cl
         omega
       subst dx;exact _cD
     · rcases exists_mem_of_ne_zero ci with ⟨c0,ai⟩;set f:=c.erase c0
       have b7:f≠0:=by intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem ai] at this;simp at this;omega
       have ab:∀ x ∈ f,0< x:=fun x hx=>a0 x (mem_of_mem_erase hx)
       have al:f.sum=d - c0:=by have:=congrArg Multiset.sum (cons_erase ai);rw [t,sum_cons] at this;dsimp only [f];omega
       have c5:c0< d:=by rcases exists_mem_of_ne_zero b7 with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=ab z hz;omega
       have b8:f.card=c.card - 1:=card_erase_of_mem ai
       have c6:({d - c0}+f).gcd*(({d - c0}:Multiset ℕ).card+f.card - 1)≤ d - c0:=by
         have h1:f.card*({d - c0}+f).gcd≤ f.sum :=
           _e (fun z hz=>le_of_dvd (ab z hz) (gcd_dvd (mem_add.mpr (Or.inr hz))))
         simp only [card_singleton];rw [al] at h1
         have:1+f.card - 1=f.card:=by omega
         rw [this,mul_comm];exact h1
       have a7:=ih (n - 1) (by omega) (d:=d - c0) (b:={d - c0}) (c:=f)
         (by simp [b8];omega) (by simp) b7 (by intro x hx;simp at hx;omega) ab
         (by simp) al c6
       have a2:=_aD a7
       have c7:f.card+(0:Multiset ℕ).card≤ d - c0:=by have:=_e (m:=1) (s:=f) (fun z hz=>ab z hz);simp [al] at this ⊢;omega
       have a8:=_aa (d:=d - c0) (m:=c0) (y0:=d) (b:=f) (c:=0)
         (a0 c0 ai) c5 c7 a2
       have a1:=_aD (_at (d':=d) (by omega) a8)
       rwa [cons_erase ai] at a1
   · by_cases dc:c.card=1
     · rcases card_eq_one.mp dc with ⟨cv,rfl⟩
       have dw:cv=d:=by simpa using t
       subst cv
       have dv:b.card+1=n:=by simpa using hn
       rcases exists_mem_of_ne_zero bx with ⟨b0,aj⟩;set i:=b.erase b0
       have b9:i≠0:=by intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem aj] at this;simp at this;omega
       have ac:∀ x ∈ i,0< x:=fun x hx=>o x (mem_of_mem_erase hx)
       have am:i.sum=d - b0:=by have:=congrArg Multiset.sum (cons_erase aj);rw [r,sum_cons] at this;dsimp only [i];omega
       have c8:b0< d:=by rcases exists_mem_of_ne_zero b9 with ⟨z,hz⟩;have h1:=le_sum_of_mem hz;have h2:=ac z hz;omega
       have ba:i.card=b.card - 1:=card_erase_of_mem aj
       have c6:(i+{d - b0}).gcd*(i.card+({d - b0}:Multiset ℕ).card - 1)≤ d - b0:=by
         have h1:i.card*(i+{d - b0}).gcd≤ i.sum :=
           _e (fun z hz=>le_of_dvd (ac z hz) (gcd_dvd (mem_add.mpr (Or.inl hz))))
         simp only [card_singleton];rw [am] at h1
         have:i.card+1 - 1=i.card:=by omega
         rw [this,mul_comm];exact h1
       have a7:=ih (n - 1) (by omega) (d:=d - b0) (b:=i) (c:={d - b0})
         (by simp [ba];omega) b9 (by simp) ac (by intro x hx;simp at hx;omega)
         am (by simp) c6
       have c9:i.card+(0:Multiset ℕ).card≤ d - b0:=by have:=_e (m:=1) (s:=i) (fun z hz=>ac z hz);simp [am] at this ⊢;omega
       have a8:=_aa (d:=d - b0) (m:=b0) (y0:=d) (b:=i) (c:=0)
         (o b0 aj) c8 c9 a7
       have a1:=_at (d':=d) (by omega) a8
       rwa [cons_erase aj] at a1
     ·
       have d2:2≤ b.card:=by omega
       have d3:2≤ c.card:=by omega
       have aa:∀ {b' c':Multiset ℕ},
           b'.card=2→2≤ c'.card→ b'.card+c'.card=n →
           (∀ x ∈ b',0< x)→(∀ x ∈ c',0< x) →
           b'.sum=d→ c'.sum=d→(b'+c').gcd=1→ b'.card+c'.card - 1≤ d →
           _Z d b' c':=by
         intro b' c' dg dh dt hb'pos hc'pos hb'sum hc'sum bm hle';rcases Multiset.card_eq_two.mp dg with ⟨u1,u2,rfl⟩
         have d4:∃ b1 b2:ℕ,({u1,u2}:Multiset ℕ)={b1,b2}∧b1≤ b2:=by
           by_cases e6:u1≤ u2
           · exact ⟨u1,u2,rfl,e6⟩
           · exact ⟨u2,u1,pair_comm u1 u2,by omega⟩
         rcases d4 with ⟨b1,b2,cy,hb12⟩;rw [cy] at hb'pos hb'sum bm hle' dt ⊢
         have hn'':2+c'.card=n:=by simpa using dt
         have di:2+c'.card - 1≤ d:=by simpa using hle'
         have bb:c'≠0:=card_pos.mp (by omega)
         rcases _bc bb with ⟨ay,v,av⟩
         have bn:0< b1:=hb'pos b1 (by simp)
         have cz:0< b2:=hb'pos b2 (by simp)
         have ap:b1+b2=d:=by simpa using hb'sum
         by_cases b5:b1< ay
         · set a:=c'.erase ay;set c2:=(ay - b1)::ₘa
           have an:c2.sum=d - b1:=by have:=congrArg Multiset.sum (cons_erase v);rw [hc'sum,sum_cons] at this;simp only [c2,a,sum_cons];omega
           have ao:∀ z ∈ c2,0< z:=fun z hz=>by
             rcases mem_cons.mp hz with rfl|h'
             · omega
             · exact hc'pos z (mem_of_mem_erase h')
           have bc:c2.card=c'.card:=by simp only [c2,card_cons,a,card_erase_of_mem v,Nat.pred_eq_sub_one];omega
           have ca:({b2}+c2).gcd*(({b2}:Multiset ℕ).card+c2.card - 1)≤ d - b1:=by
             have h1:c2.card*({b2}+c2).gcd≤ c2.sum :=
               _e (fun z hz=>le_of_dvd (ao z hz) (gcd_dvd (mem_add.mpr (Or.inr hz))))
             simp only [card_singleton];rw [an] at h1
             have:1+c2.card - 1=c2.card:=by omega
             rw [this,mul_comm];exact h1
           have a7:=ih (n - 1) (by omega) (d:=d - b1) (b:={b2}) (c:=c2)
             (by simp [bc];omega) (by simp) (by simp [c2])
             (fun z hz=>by simp at hz;omega) ao (by simp;omega) an ca
           have bo:({b2}:Multiset ℕ).card+a.card≤ d - b1:=by have h1:=_e (m:=1) (s:=c2) (fun z hz=>ao z hz);simp only [mul_one,an,c2,card_cons] at h1;simp only [card_singleton];omega
           have a8:=_aa (d:=d - b1) (m:=b1) (y0:=ay) (b:={b2}) (c:=a)
             bn b5 bo a7
           have a1:=_at (d':=d) (by omega) a8
           have cm:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [cm,cons_erase v] at a1;exact a1
         ·
           rcases _aH bb with ⟨x,hx_in,ak⟩;set a:=c'.erase x
           have a6:a≠0:=by intro h0;have:=congrArg Multiset.card h0;rw [card_erase_of_mem hx_in] at this;simp at this;omega
           have k:∀ z ∈ a,0< z:=fun z hz=>hc'pos z (mem_of_mem_erase hz)
           have j:a.sum=d - x:=by have:=congrArg Multiset.sum (cons_erase hx_in);rw [hc'sum,sum_cons] at this;dsimp only [a];omega
           have e:a.card=c'.card - 1:=card_erase_of_mem hx_in
           have bd:x< b2:=by
             by_contra hge
             have hxe:x=b2:=by have:=ak ay v;omega
             have cn:b1=b2:=by have:=ak ay v;omega
             have c1:∀ z ∈ c',z=b2:=fun z hz=>by
               have:=ak z hz;have:=av z hz;omega
             have d5:c'.sum=c'.card*b2:=by
               have h1:c'=Multiset.replicate c'.card b2:=Multiset.eq_replicate.mpr ⟨rfl,c1⟩
               conv_lhs=>rw [h1];simp [smul_eq_mul]
             have aq:b2 ∣ ({b1,b2}+c').gcd:=Multiset.dvd_gcd.mpr (fun z hz=>by
               rcases mem_add.mp hz with h|h
               · simp at h;rcases h with rfl|rfl
                 · rw [cn]
                 · exact dvd_refl _
               · rw [c1 z h])
             rw [bm] at aq
             have co:b2=1:=by have:=le_of_dvd (by decide) aq;omega
             rw [co] at cn d5 ap hle';simp at hle' d5 ap;omega
           have ch:x≤ d+2 - (2+c'.card) :=
             _aP (b:={b1,b2}) (c:=c') (by simp) dh (by simp;omega) hc'sum
               (by simp at hle' ⊢;omega) (fun z hz=>by simp at hz;rcases hz with rfl|rfl <;> have:=ak ay v <;> omega) ak
           have bp:(({b1,b2 - x}:Multiset ℕ)+a).gcd*(2+a.card - 1)≤ d - x→ _Z d {b1,b2} c':=by
             intro hgd1
             have a7:=ih (n - 1) (by omega) (d:=d - x) (b:={b1,b2 - x}) (c:=a)
               (by simp [e];omega) (by simp) a6
               (fun z hz=>by simp at hz;rcases hz with rfl|rfl <;> omega) k
               (by simp;omega) j (by simpa using hgd1)
             have a2:=_aD a7;have ad:({b1,b2 - x}:Multiset ℕ)=(b2 - x)::ₘ{b1}:=pair_comm _ _;rw [ad] at a2
             have a8:=_aa (d:=d - x) (m:=x) (y0:=b2) (b:=a) (c:={b1})
               (hc'pos x hx_in) bd (by simp [e];omega) a2
             have a1:=_aD (_at (d':=d) (by omega) a8)
             have cm:(b2::ₘ({b1}:Multiset ℕ))={b1,b2}:=pair_comm _ _;rw [cm,cons_erase hx_in] at a1;exact a1
           by_cases hgd1:(({b1,b2 - x}:Multiset ℕ)+a).gcd*(2+a.card - 1)≤ d - x
           · exact bp hgd1
           ·
             set g1:=(({b1,b2 - x}:Multiset ℕ)+a).gcd;have b4:d - x< g1*(2+a.card - 1):=Nat.lt_of_not_le hgd1
             have bq:0< g1:=_ao (by simp) (fun z hz=>by
               rcases mem_add.mp hz with h|h
               · simp at h;rcases h with rfl|rfl <;> omega
               · exact k z h)
             have p:∀ z ∈ a,g1 ∣ z:=fun z hz=>gcd_dvd (mem_add.mpr (Or.inr hz))
             have cb:a.card*g1≤ d - x:=by rw [← j];exact _e (fun z hz=>le_of_dvd (k z hz) (p z hz))
             have ar:g1 ∣ d - x:=by
               have h1:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
               have h2:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
               have:d - x=b1+(b2 - x):=by omega
               rw [this];exact Nat.dvd_add h1 h2
             have ae:d - x=a.card*g1:=by
               rcases ar with ⟨q,hq⟩
               have dy:a.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact cb) bq
               have dz:q< a.card+1:=by
                 have:g1*q< g1*(2+a.card - 1):=by rw [← hq];exact b4
                 have:=Nat.lt_of_mul_lt_mul_left this;omega
               have e0:q=a.card:=by omega
               rw [hq,e0,mul_comm]
             have br:∀ z ∈ a,z=g1:=by
               intro z hz;have dj:g1≤ z:=le_of_dvd (k z hz) (p z hz)
               by_contra hne
               have dk:g1+1≤ z:=by omega
               have cp:=_e (s:=a.erase z) (m:=g1)
                 (fun w hw=>le_of_dvd (k w (mem_of_mem_erase hw)) (p w (mem_of_mem_erase hw)))
               have hs:=congrArg Multiset.sum (cons_erase hz);have e1:=card_erase_of_mem hz;rw [e1,Nat.pred_eq_sub_one] at cp;rw [j,ae,sum_cons] at hs
               have:a.card*g1=(a.card - 1)*g1+g1:=by
                 have h1:1≤ a.card:=card_pos.mpr a6
                 conv_lhs=>rw [(by omega:a.card=(a.card - 1)+1)]
                 rw [Nat.add_mul,one_mul]
               omega
             have af:¬ g1 ∣ x:=by
               intro e7
               have d6:g1 ∣ b1:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
               have be:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
               have cc:g1 ∣ b2:=by
                 have:b2=(b2 - x)+x:=by omega
                 rw [this];exact Nat.dvd_add be e7
               have bf:∀ z ∈ ({b1,b2}:Multiset ℕ)+c',g1 ∣ z:=by
                 intro z hz;rcases mem_add.mp hz with h|h
                 · simp at h;rcases h with rfl|rfl
                   · exact d6
                   · exact cc
                 · by_cases ds:z=x
                   · rwa [ds]
                   · exact p z ((mem_erase_of_ne ds).mpr h)
               have h1:=Multiset.dvd_gcd.mpr bf;rw [bm] at h1
               have cq:g1=1:=by have:=le_of_dvd (by decide) h1;omega
               rw [cq,one_mul] at b4;omega
             have bg:x< b1:=by rcases exists_mem_of_ne_zero a6 with ⟨z0,du⟩;have bh:z0=g1:=br z0 du;have bi:z0 ∈ c':=mem_of_mem_erase du;have d7:x≤ g1:=bh ▸ ak z0 bi;have hne1:x≠ g1:=fun h=>af (h ▸ dvd_refl g1);have hle2:g1≤ b1:=le_trans (bh ▸ av z0 bi) (le_of_not_gt b5);omega
             set g2:=(({b2,b1 - x}:Multiset ℕ)+a).gcd
             have ca:g2*(2+a.card - 1)≤ d - x:=by
               by_contra h2
               have cr:d - x< g2*(2+a.card - 1):=Nat.lt_of_not_le h2;have as:∀ z ∈ a,g2 ∣ z:=fun z hz=>gcd_dvd (mem_add.mpr (Or.inr hz))
               have cd:a.card*g2≤ d - x:=by rw [← j];exact _e (fun z hz=>le_of_dvd (k z hz) (as z hz))
               have au:g2 ∣ d - x:=by
                 have h1:g2 ∣ b2:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have e2:g2 ∣ b1 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
                 have:d - x=b2+(b1 - x):=by omega
                 rw [this];exact Nat.dvd_add h1 e2
               rcases au with ⟨q,hq⟩
               have bs:0< g2:=_ao (by simp) (fun z hz=>by
                 rcases mem_add.mp hz with h|h
                 · simp at h;rcases h with rfl|rfl <;> omega
                 · exact k z h)
               have dy:a.card≤ q:=Nat.le_of_mul_le_mul_left (by rw [mul_comm,← hq];exact cd) bs
               have dz:q< a.card+1:=by
                 have:g2*q< g2*(2+a.card - 1):=by rw [← hq];exact cr
                 have:=Nat.lt_of_mul_lt_mul_left this;omega
               have aw:d - x=a.card*g2:=by rw [hq,(by omega:q=a.card),mul_comm]
               have d8:g1=g2:=Nat.eq_of_mul_eq_mul_left (card_pos.mpr a6) (ae.symm.trans aw)
               have cc:g1 ∣ b2:=d8 ▸ gcd_dvd (mem_add.mpr (Or.inl (by simp)))
               have be:g1 ∣ b2 - x:=gcd_dvd (mem_add.mpr (Or.inl (by simp)))
               have:x=b2 - (b2 - x):=by omega
               exact af (this ▸ Nat.dvd_sub cc be)
             have a7:=ih (n - 1) (by omega) (d:=d - x) (b:={b2,b1 - x}) (c:=a)
               (by simp [e];omega) (by simp) a6
               (fun z hz=>by simp at hz;rcases hz with rfl|rfl <;> omega) k
               (by simp;omega) j
               (by change g2*(({b2,b1 - x}:Multiset ℕ).card+a.card - 1)≤ d - x;simpa using ca)
             have a2:=_aD a7;have ad:({b2,b1 - x}:Multiset ℕ)=(b1 - x)::ₘ{b2}:=pair_comm _ _;rw [ad] at a2
             have a8:=_aa (d:=d - x) (m:=x) (y0:=b1) (b:=a) (c:={b2})
               (hc'pos x hx_in) bg (by simp [e];omega) a2
             have a1:=_aD (_at (d':=d) (by omega) a8)
             have cm:(b1::ₘ({b2}:Multiset ℕ))={b1,b2}:=rfl;rw [cm,cons_erase hx_in] at a1;exact a1
       by_cases dd:b.card=2
       · exact aa dd d3 hn o a0 r t bz df
       · by_cases de:c.card=2
         · exact _aD (aa de d2 (by omega) a0 o t r
             (by rwa [add_comm]) (by omega))
         · have dl:3≤ b.card:=by omega
           have dm:3≤ c.card:=by omega
           rcases _aH bx with ⟨xb,a3,a4⟩;rcases _aH ci with ⟨xc,a9,a5⟩;rcases _bc ci with ⟨yc,az,cf⟩;rcases _bc bx with ⟨yb,b3,cg⟩
           have c3:¬ (yc≤ xb∧yb≤ xc):=by
             rintro ⟨h1,h2⟩
             have bf:∀ z ∈ b+c,z=xb:=by
               intro z hz;rcases mem_add.mp hz with h|h
               · have:=a4 z h;have:=cg z h;have:=a5 yc az;omega
               · have:=a5 z h;have:=cf z h;have:=a4 yb b3;omega
             have bj:xb ∣ (b+c).gcd:=Multiset.dvd_gcd.mpr (fun z hz=>by rw [bf z hz])
             rw [bz] at bj
             have cs:xb=1:=by have:=o xb a3;have:=le_of_dvd (by decide) bj;omega
             have hbs:b.sum=b.card:=by
               have d9:b=Multiset.replicate b.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz=>cs ▸ bf z (mem_add.mpr (Or.inl hz))⟩
               conv_lhs=>rw [d9];simp
             have d5:c.sum=c.card:=by
               have d9:c=Multiset.replicate c.card 1:=Multiset.eq_replicate.mpr ⟨rfl,fun z hz=>cs ▸ bf z (mem_add.mpr (Or.inr hz))⟩
               conv_lhs=>rw [d9];simp
             omega
           by_cases bl:xb≤ xc∧xb< yc
           · rcases _b1 dl dm o a0 r t bz df
                 a3 a4 (fun z hz=>le_trans bl.1 (a5 z hz)) az bl.2 with
               ⟨y,hy_in,hxb_lty,hgd_next⟩
             set ag:=b.erase xb;set a:=c.erase y
             have ah:ag.sum=d - xb:=by have:=congrArg Multiset.sum (cons_erase a3);rw [r,sum_cons] at this;dsimp only [ag];omega
             have j:((y - xb)::ₘa).sum=d - xb:=by have:=congrArg Multiset.sum (cons_erase hy_in);rw [t,sum_cons] at this;simp only [sum_cons,a];omega
             have u:ag.card=b.card - 1:=card_erase_of_mem a3;have e:a.card=c.card - 1:=card_erase_of_mem hy_in
             have d0:xb≤ d+2 - (b.card+c.card) :=
               _aP d2 d3 r t df a4 (fun z hz=>le_trans bl.1 (a5 z hz))
             have a7:=ih (n - 1) (by omega) (d:=d - xb) (b:=ag) (c:=(y - xb)::ₘa)
               (by simp [u,e];omega)
               (card_pos.mp (by omega)) (by simp)
               (fun z hz=>o z (mem_of_mem_erase hz))
               (fun z hz=>by rcases mem_cons.mp hz with rfl|h';omega;exact a0 z (mem_of_mem_erase h'))
               ah j (by simpa [u,e,(by omega:b.card - 1+(c.card - 1+1) - 1=b.card+c.card - 2)] using hgd_next)
             have a8:=_aa (d:=d - xb) (m:=xb) (y0:=y) (b:=ag) (c:=a)
               (o xb a3) hxb_lty (by omega) a7
             have ct:xb≤ d:=r ▸ le_sum_of_mem a3
             have a1:=_at (d':=d) (by omega) a8
             rw [cons_erase a3,cons_erase hy_in] at a1;exact a1
           · have ax:xc≤ xb∧xc< yb:=by
               have h1:xb≤ yb:=a4 yb b3;have h2:xc≤ yc:=a5 yc az
               by_cases hle':xb≤ xc
               · have:yc≤ xb:=by omega
                 omega
               · omega
             rcases _b1 dm dl a0 o t r (by rwa [add_comm]) (by omega)
                 a9 a5 (fun z hz=>le_trans ax.1 (a4 z hz)) b3 ax.2 with
               ⟨y,hy_in,hxc_lty,hgd_next⟩
             set a:=c.erase xc;set ag:=b.erase y
             have j:a.sum=d - xc:=by have:=congrArg Multiset.sum (cons_erase a9);rw [t,sum_cons] at this;dsimp only [a];omega
             have ah:((y - xc)::ₘag).sum=d - xc:=by have:=congrArg Multiset.sum (cons_erase hy_in);rw [r,sum_cons] at this;simp only [sum_cons,ag];omega
             have e:a.card=c.card - 1:=card_erase_of_mem a9;have u:ag.card=b.card - 1:=card_erase_of_mem hy_in
             have d1:xc≤ d+2 - (c.card+b.card) :=
               _aP d3 d2 t r (by omega) a5 (fun z hz=>le_trans ax.1 (a4 z hz))
             have a7:=ih (n - 1) (by omega) (d:=d - xc) (b:=a) (c:=(y - xc)::ₘag)
               (by simp [e,u];omega)
               (card_pos.mp (by omega)) (by simp)
               (fun z hz=>a0 z (mem_of_mem_erase hz))
               (fun z hz=>by rcases mem_cons.mp hz with rfl|h';omega;exact o z (mem_of_mem_erase h'))
               j ah (by simpa [e,u,(by omega:c.card - 1+(b.card - 1+1) - 1=c.card+b.card - 2)] using hgd_next)
             have a8:=_aa (d:=d - xc) (m:=xc) (y0:=y) (b:=a) (c:=ag)
               (a0 xc a9) hxc_lty (by omega) a7
             have cu:xc≤ d:=t ▸ le_sum_of_mem a9
             have a1:=_aD (_at (d':=d) (by omega) a8)
             rw [cons_erase a9,cons_erase hy_in] at a1;exact a1
  intro d b c hn bx ci o a0 r t hgd
  have ce:b+c≠0:=by intro h;have:=congrArg Multiset.card h;simp at this;exact bx this.1
  have bt:∀ x ∈ b+c,0< x:=fun x hx=>by
   rcases mem_add.mp hx with h|h;exact o x h;exact a0 x h
  have l:0< (b+c).gcd:=_ao ce bt
  have b6:1≤ d:=by rcases exists_mem_of_ne_zero bx with ⟨x,hx⟩;have h1:x≤ b.sum:=le_sum_of_mem hx;have:=o x hx;omega
  set g:=(b+c).gcd;have dn:∀ x ∈ b,g ∣ x:=fun x hx=>gcd_dvd (mem_add.mpr (Or.inl hx));have dp:∀ x ∈ c,g ∣ x:=fun x hx=>gcd_dvd (mem_add.mpr (Or.inr hx));have da:=_c7 l dn;have dq:=_c7 l dp
  have cw:g ∣ d:=by rw [← r];exact ⟨(b.map (· / g)).sum,by rw [← da.2,mul_comm]⟩
  set b':=b.map (· / g)
  set c':=c.map (· / g)
  set d':=d / g
  have hb'sum:b'.sum=d':=by apply Nat.eq_of_mul_eq_mul_right l;rw [da.2,r,Nat.div_mul_cancel cw]
  have hc'sum:c'.sum=d':=by apply Nat.eq_of_mul_eq_mul_right l;rw [dq.2,t,Nat.div_mul_cancel cw]
  have hb'pos:∀ y ∈ b',0< y:=fun y hy=>by
   rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (le_of_dvd (o x hx) (dn x hx)) l
  have hc'pos:∀ y ∈ c',0< y:=fun y hy=>by
   rcases Multiset.mem_map.mp hy with ⟨x,hx,rfl⟩;exact Nat.div_pos (le_of_dvd (a0 x hx) (dp x hx)) l
  have bu:(b'+c').gcd=1:=by
   apply Nat.eq_one_of_dvd_one
   have bk:∀ x ∈ b+c,g*(b'+c').gcd ∣ x:=by
     intro x hx;have e3:g ∣ x:=gcd_dvd hx
     have hx_in:x / g ∈ b'+c':=by
       rcases mem_add.mp hx with h|h
       · exact mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h))
       · exact mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h))
     have h3:=Nat.mul_dvd_mul_left g (gcd_dvd hx_in)
     rwa [Nat.mul_div_cancel' e3] at h3
   have h5:g*(b'+c').gcd≤ g:=le_of_dvd l (Multiset.dvd_gcd.mpr bk)
   have dr:0< (b'+c').gcd:=_ao (by simp [b',c',bx]) (fun y hy=>by
     rcases mem_add.mp hy with h|h;exact hb'pos y h;exact hc'pos y h)
   have d7:(b'+c').gcd≤1:=Nat.le_of_mul_le_mul_left (by simpa using h5:g*(b'+c').gcd≤ g*1) l
   have db:(b'+c').gcd=1:=by omega
   rw [db]
  have bw:1≤ d':=Nat.div_pos (le_of_dvd b6 cw) l
  have hle':b'.card+c'.card - 1≤ d':=by
   rw [Multiset.card_map,Multiset.card_map]
   have:g*(b.card+c.card - 1)≤ g*d':=by rwa [Nat.mul_div_cancel' cw]
   exact Nat.le_of_mul_le_mul_left this l
  have e4:=c4 (d:=d') (b:=b') (c:=c') (by simp [b',c',hn]) (by simp [b',bx]) (by simp [c',ci])
   hb'pos hc'pos hb'sum hc'sum bu hle'
  have cx:=_cI bw l e4;rw [da.1,dq.1] at cx;exact _at (Nat.div_mul_cancel cw) cx
private def _V (d:ℕ) (b c:Multiset ℕ) (w v:ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
  x*y*z=1∧Transitive x y z ∧
  fullCycleType x=(b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1 ∧
  fullCycleType y=b∧fullCycleType z=c ∧
  oL y u=w∧oL z u=v
private lemma _bR {d d':ℕ} (h:d=d') {b c:Multiset ℕ} {w v:ℕ} (ht:_V d b c w v):_V d' b c w v:=by subst h;exact ht
private lemma _bT {d:ℕ} {b c:Multiset ℕ} {w v:ℕ} (ht:_V d b c w v):_V d c b v w:=by
 rcases ht with ⟨x,y,z,u,h,k,l,m,n,o,p⟩
 have a:x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
   calc x⁻¹ * z⁻¹ * y⁻¹ = (y*z*x)⁻¹ := by group
    _=(x⁻¹ * (x*y*z)*x)⁻¹ := by group
    _=1:=by rw [h];group
 have e:Transitive x⁻¹ z⁻¹ y⁻¹ := by
   have f:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
      Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
    rw [closure_le];intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg;rcases hg with hg|hg|hg
    · rw [hg];simpa using Subgroup.inv_mem _
       (subset_closure (by simp:x⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
    · rw [hg];simpa using Subgroup.inv_mem _
       (subset_closure (by simp:y⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
    · rw [hg];simpa using Subgroup.inv_mem _
       (subset_closure (by simp:z⁻¹ ∈ ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d)))))
   intro i j;rcases k i j with ⟨g,hg,q⟩;exact ⟨g,f hg,q⟩
 refine ⟨x⁻¹,z⁻¹,y⁻¹,u,a,e,?_,?_,?_,?_,?_⟩
 · rw [_z,l,add_comm c.card b.card]
 · rw [_z,n]
 · rw [_z,m]
 · rw [_ce,p]
 · rw [_ce,o]
private lemma _cn {d₁ d₂:ℕ}
  {x₁ y₁ z₁:Perm (Fin d₁)} {x₂ y₂ z₂:Perm (Fin d₂)}
  (p:x₁*y₁*z₁=1) (q:x₂*y₂*z₂=1)
  (a1:Transitive x₁ y₁ z₁) (a2:Transitive x₂ y₂ z₂)
  (u₁:Fin d₁) (u₂:Fin d₂) :
  let e₁:=finSumFinEquiv (Sum.inl u₁);let e₂:=finSumFinEquiv (Sum.inr u₂);let τ := swap e₁ e₂
  Transitive (_i x₁ x₂) (_i y₁ y₂ * τ) (τ * _i z₁ z₂):=by
 intro e₁ e₂ τ;let x':Perm (Fin (d₁ + d₂)):=_i x₁ x₂;let y':Perm (Fin (d₁ + d₂)):=_i y₁ y₂ * τ;let z':Perm (Fin (d₁ + d₂)) := τ * _i z₁ z₂
 have a6:x'*y'*z'=1:=by
  calc x'*y'*z'=_i x₁ x₂*_i y₁ y₂*(τ * τ)*_i z₁ z₂:=by simp only [x',y',z',mul_assoc]
   _=_i (x₁*y₁*z₁) (x₂*y₂*z₂):=by simp only [τ,swap_mul_self,mul_one,← _bn]
   _=1:=by rw [p,q,_bF]
 rw [_aO a6];let H:=Subgroup.closure ({x',y'}:Set (Perm (Fin (d₁ + d₂))));have w:x' ∈ H:=subset_closure (Set.mem_insert x' _);have m:y' ∈ H:=subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton y'));have r:¬ (_i y₁ y₂).SameCycle e₁ e₂:=_q y₁ y₂ u₁ u₂
 have e:y'.SameCycle e₁ e₂ :=
  (_l (_i y₁ y₂) r e₂).mpr (Or.inr (SameCycle.refl _ e₂))
 have f:y'.SameCycle e₁ (finSumFinEquiv (Sum.inl (y₁ u₁))) :=
  (_l (_i y₁ y₂) r _).mpr
   (Or.inl ⟨1,by rw [zpow_one];exact _av y₁ y₂ u₁⟩)
 have k:y'.SameCycle e₂ (finSumFinEquiv (Sum.inr (y₂ u₂))) :=
  e.symm.trans ((_l (_i y₁ y₂) r _).mpr
   (Or.inr ⟨1,by rw [zpow_one];exact _aq y₁ y₂ u₂⟩))
 rcases f with ⟨a7,a8⟩;rcases k with ⟨a9,aa⟩;rcases e with ⟨km,af⟩
 let x:Fin d₁→ Prop:=fun i=>∃ g ∈ H,g e₁=finSumFinEquiv (Sum.inl i);have t:x u₁:=⟨1,H.one_mem,rfl⟩
 have y:∀ i:Fin d₁,x i:=by
  let ab:Subgroup (Perm (Fin d₁)):={
   carrier:={ g₁ | ∀ i,x i↔x (g₁ i) }
   mul_mem':=fun ha hb i=>(hb i).trans (ha _)
   one_mem':=fun _=>Iff.rfl
   inv_mem':=fun {a} ha i=>by
     have:=(ha (a⁻¹ i)).symm;simpa using this
  }
  have a3:Subgroup.closure ({x₁,y₁}:Set (Perm (Fin d₁)))≤ ab:=by
   rw [closure_le];intro g₁ c;simp only [mem_insert_iff,mem_singleton_iff] at c;rcases c with c|c
   · rw [c];intro i;constructor
     · rintro ⟨g,hg,hgi⟩
       exact ⟨x'*g,H.mul_mem w hg,by rw [mul_apply,hgi,_av]⟩
     · rintro ⟨g,hg,hgi⟩
       refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem w) hg,?_⟩;rw [mul_apply,hgi];change (_i x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inl (x₁ i)))=_;rw [_bm,_av,_T]
   · rw [c];intro i;constructor
     · rintro ⟨g,hg,hgi⟩
       by_cases hi:i=u₁
       · subst hi;exact ⟨y' ^ a7,zpow_mem H m a7,a8⟩
       · have n:finSumFinEquiv (Sum.inl i)≠ e₁:=fun h =>
          hi (Sum.inl.inj (finSumFinEquiv.injective h))
         have o:finSumFinEquiv (Sum.inl i)≠ e₂:=fun h =>
          Sum.inl_ne_inr (finSumFinEquiv.injective h)
         refine ⟨y'*g,H.mul_mem m hg,?_⟩;rw [mul_apply,hgi];change _i y₁ y₂ (τ (finSumFinEquiv (Sum.inl i)))=_;rw [swap_apply_of_ne_of_ne n o,_av]
     · rintro ⟨g,hg,hgi⟩
       by_cases hi:i=u₁
       · subst hi;exact t
       · have n:finSumFinEquiv (Sum.inl i)≠ e₁:=fun h =>
          hi (Sum.inl.inj (finSumFinEquiv.injective h))
         have o:finSumFinEquiv (Sum.inl i)≠ e₂:=fun h =>
          Sum.inl_ne_inr (finSumFinEquiv.injective h)
         refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem m) hg,?_⟩;rw [mul_apply,hgi]
         have a4:y'⁻¹ = τ * _i y₁⁻¹ y₂⁻¹ := by simp only [y',τ,mul_inv_rev,swap_inv,_bm]
         rw [a4,mul_apply,_av,_T, swap_apply_of_ne_of_ne n o]
  intro i;rcases ((_aO p).mp a1) u₁ i with ⟨g₁,c,hgi⟩;exact hgi ▸ (a3 c u₁).mp t
 let z:Fin d₂→ Prop:=fun j=>∃ g ∈ H,g e₂=finSumFinEquiv (Sum.inr j);have u:z u₂:=⟨1,H.one_mem,rfl⟩
 have a0:∀ j:Fin d₂,z j:=by
  let ac:Subgroup (Perm (Fin d₂)):={
   carrier:={ g₂ | ∀ j,z j↔z (g₂ j) }
   mul_mem':=fun ha hb j=>(hb j).trans (ha _)
   one_mem':=fun _=>Iff.rfl
   inv_mem':=fun {a} ha j=>by
     have:=(ha (a⁻¹ j)).symm;simpa using this
  }
  have a5:Subgroup.closure ({x₂,y₂}:Set (Perm (Fin d₂)))≤ ac:=by
   rw [closure_le];intro g₂ d;simp only [mem_insert_iff,mem_singleton_iff] at d;rcases d with d|d
   · rw [d];intro j;constructor
     · rintro ⟨g,hg,hgj⟩
       exact ⟨x'*g,H.mul_mem w hg,by rw [mul_apply,hgj,_aq]⟩
     · rintro ⟨g,hg,hgj⟩
       refine ⟨x'⁻¹ * g,H.mul_mem (H.inv_mem w) hg,?_⟩;rw [mul_apply,hgj];change (_i x₁ x₂)⁻¹ (finSumFinEquiv (Sum.inr (x₂ j)))=_;rw [_bm,_aq,_T]
   · rw [d];intro j;constructor
     · rintro ⟨g,hg,hgj⟩
       by_cases hj:j=u₂
       · subst hj;exact ⟨y' ^ a9,zpow_mem H m a9,aa⟩
       · have n:finSumFinEquiv (Sum.inr j)≠ e₁:=fun h =>
          Sum.inr_ne_inl (finSumFinEquiv.injective h)
         have o:finSumFinEquiv (Sum.inr j)≠ e₂:=fun h =>
          hj (Sum.inr.inj (finSumFinEquiv.injective h))
         refine ⟨y'*g,H.mul_mem m hg,?_⟩;rw [mul_apply,hgj];change _i y₁ y₂ (τ (finSumFinEquiv (Sum.inr j)))=_;rw [swap_apply_of_ne_of_ne n o,_aq]
     · rintro ⟨g,hg,hgj⟩
       by_cases hj:j=u₂
       · subst hj;exact u
       · have n:finSumFinEquiv (Sum.inr j)≠ e₁:=fun h =>
          Sum.inr_ne_inl (finSumFinEquiv.injective h)
         have o:finSumFinEquiv (Sum.inr j)≠ e₂:=fun h =>
          hj (Sum.inr.inj (finSumFinEquiv.injective h))
         refine ⟨y'⁻¹ * g,H.mul_mem (H.inv_mem m) hg,?_⟩;rw [mul_apply,hgj]
         have a4:y'⁻¹ = τ * _i y₁⁻¹ y₂⁻¹ := by simp only [y',τ,mul_inv_rev,swap_inv,_bm]
         rw [a4,mul_apply,_aq,_T, swap_apply_of_ne_of_ne n o]
  intro j;rcases ((_aO q).mp a2) u₂ j with ⟨g₂,d,hgj⟩;exact hgj ▸ (a5 d u₂).mp u
 have l:∀ v:Fin (d₁ + d₂),∃ g ∈ H,g e₁=v:=by
  intro v;obtain ⟨s,rfl⟩:=finSumFinEquiv.surjective v
  cases s with
  | inl i=>exact y i
  | inr j =>
   rcases a0 j with ⟨g,hg,hgj⟩;refine ⟨g*y' ^ km,H.mul_mem hg (zpow_mem H m km),?_⟩;rw [mul_apply,af,hgj]
 intro a b;rcases l a with ⟨ga,ag,ad⟩;rcases l b with ⟨gb,ah,ae⟩;refine ⟨gb*ga⁻¹,H.mul_mem ah (H.inv_mem ag),?_⟩;rw [mul_apply,← ad,_T,ae]
private lemma _bM {d v:ℕ} {b_rem c_rem:Multiset ℕ} (hv2:2≤ v) (hf3:3≤ b_rem.card+c_rem.card+1) (m:∀ x ∈ b_rem,0< x) (n:∀ y ∈ c_rem,0< y) (a6:1+b_rem.sum=d) (ag:v+c_rem.sum=d) (hle:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem):_V d (1::ₘb_rem) (v::ₘc_rem) 1 v:=by
 have r:b_rem≠0:=by intro h0;subst h0;simp at a6;omega
 have aa:1≤ d:=by omega
 have ab:(b_rem+((v - 1)::ₘc_rem)).gcd=1:=by
  apply _M;rcases h1 with ai|aj
  · exact mem_add.mpr (Or.inl ai)
  · exact mem_add.mpr (Or.inr (mem_cons_of_mem aj))
 have a:b_rem.card+((v - 1)::ₘc_rem).card - 1=b_rem.card+c_rem.card:=by simp only [card_cons];omega
 have ah:_Z (d - 1) b_rem ((v - 1)::ₘc_rem):=by
  apply _L (b_rem.card+((v - 1)::ₘc_rem).card) rfl r
    (by simp) m
  · intro y hy;rcases mem_cons.mp hy with rfl|ak
    · omega
    · exact n y ak
  · omega
  · simp only [sum_cons];omega
  · rw [ab,one_mul,a];omega
 rcases ah with ⟨i,e,j,g,o,w,ae,z,a0,k,_,a1⟩;rcases _d (k ▸ mem_cons_self (v - 1) c_rem) with ⟨af,a9⟩;rcases a1 af with ⟨b,a2,a3⟩
 have q:oL j b=v - 1:=by rw [← _a a2,a9]
 have a7:oL i (e b)=b_rem.card+c_rem.card:=by rw [← _a a3,ae,a]
 have a8:=_b7 o w b;rcases a8 with ⟨p,a4,f,a5,l,al,am,_,_,_,_⟩
 have s:fullCycleType (_f i*swap (e b).succ 0) =
    (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
  rw [a7,z,a] at f
  have ac:d - 1 - (b_rem.card+c_rem.card)=d - (b_rem.card+c_rem.card+1):=by omega
  rw [ac] at f
  have c:fullCycleType (_f i*swap (e b).succ 0)+{b_rem.card+c_rem.card} =
      ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
      {b_rem.card+c_rem.card}:=by
    calc fullCycleType (_f i*swap (e b).succ 0)+{b_rem.card+c_rem.card}
       = ((b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
        {b_rem.card+c_rem.card+1}:=f
      _=((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
        {b_rem.card+c_rem.card} :=
       _P _ _ _
  exact add_right_cancel c
 have t:fullCycleType (_f e)=1::ₘb_rem:=by rw [a5,a0,_D]
 have u:fullCycleType (swap b.succ 0*_f j)=v::ₘc_rem:=by
  rw [q,k,show v - 1+1=v by omega] at l
  have c:fullCycleType (swap b.succ 0*_f j)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
    calc fullCycleType (swap b.succ 0*_f j)+{v - 1}
       = ((v - 1)::ₘc_rem)+{v}:=l
      _=(v::ₘc_rem)+{v - 1}:=_P _ _ _
  exact add_right_cancel c
 have ad:d - 1+1=d:=by omega
 apply _bR ad
 refine ⟨_f i*swap (e b).succ 0,_f e,swap b.succ 0*_f j,0,
  p,a4,?_,t,u,al,by rw [am,q];omega⟩
 have h:(1::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
 rw [h,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact s
private lemma _bk {d w v:ℕ} {b_rem c_rem:Multiset ℕ} (hw2:2≤ w) (hv2:2≤ v) (h:∀ x ∈ b_rem,0< x) (i:∀ y ∈ c_rem,0< y) (l:w+b_rem.sum=d) (m:v+c_rem.sum=d) (a3:b_rem.card+c_rem.card+1≤ d) (h1:1 ∈ b_rem∨1 ∈ c_rem) (n:∀ x ∈ b_rem,x=1):_V d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 have q:((w::ₘb_rem)+(v::ₘc_rem)).gcd=1:=by
  apply _M;rcases h1 with a6|a7
  · exact mem_add.mpr (Or.inl (mem_cons_of_mem a6))
  · exact mem_add.mpr (Or.inr (mem_cons_of_mem a7))
 have f:(w::ₘb_rem).card+(v::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
 have a4:_Z d (w::ₘb_rem) (v::ₘc_rem):=by
  apply _L ((w::ₘb_rem).card+(v::ₘc_rem).card) rfl
    (by simp) (by simp)
  · intro x hx;rcases mem_cons.mp hx with rfl|a8
    · omega
    · exact h x a8
  · intro y hy;rcases mem_cons.mp hy with rfl|a9
    · omega
    · exact i y a9
  · simp only [sum_cons];exact l
  · simp only [sum_cons];exact m
  · rw [q,one_mul,f];exact a3
 rcases a4 with ⟨x,y,z,_,o,a1,_,aa,t,a2,_,_⟩;rcases _d (a2 ▸ mem_cons_self v c_rem) with ⟨b,p⟩
 have a5:∃ u:Fin d,z.SameCycle b u∧oL y u=w:=by
  by_contra hnone
  push Not at hnone
  have c:∀ u:Fin d,z.SameCycle b u→ y u=u:=by
    intro u e;have r:oL y u ∈ w::ₘb_rem:=t ▸ _X y u;rcases mem_cons.mp r with ab|ac
    · exact absurd ab (hnone u e)
    · exact (_s y u).mp (n _ ac)
  let K:Subgroup (Perm (Fin d)):={
    carrier:={ g | ∀ u,z.SameCycle b u↔z.SameCycle b (g u) }
    mul_mem':=fun ha hb u=>(hb u).trans (ha _)
    one_mem':=fun _=>Iff.rfl
    inv_mem':=fun {a} ha u=>by have:=(ha (a⁻¹ u)).symm;simpa using this
  }
  have s:Subgroup.closure ({y,z}:Set (Perm (Fin d)))≤ K:=by
    rw [closure_le];intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg;rcases hg with hg|hg
    · rw [hg];intro u;constructor
      · intro e;rw [c u e];exact e
      · intro e;have j:=c (y u) e;have:y u=u:=y.injective j
        rwa [this] at e
    · rw [hg];intro u;constructor
      · intro e;exact e.trans ⟨1,by simp⟩
      · intro e;exact e.trans ⟨-1,by simp⟩
  rcases _d (t ▸ mem_cons_self w b_rem) with ⟨ew,hew⟩;rcases ((_B o).mp a1) b ew with ⟨g,hg,ad⟩;have k:z.SameCycle b ew:=ad ▸ (s hg b).mp (SameCycle.refl z b);have a0:oL y ew=1:=(_s y ew).mpr (c ew k);omega
 rcases a5 with ⟨u,e,ae⟩
 exact ⟨x,y,z,u,o,a1,aa,t,a2,ae,by rw [← _a e,p]⟩
private lemma _bS {d:ℕ} {b_rem c_rem:Multiset ℕ} (hf4:4≤ b_rem.card+c_rem.card+1) (ai:c_rem≠0) (b8:1 ∈ b_rem) (ab:∀ x ∈ b_rem,0< x) (ac:∀ y ∈ c_rem,0< y) (b6:2+b_rem.sum=d) (b7:2+c_rem.sum=d) (hle:b_rem.card+c_rem.card+1≤ d):_V d (2::ₘb_rem) (2::ₘc_rem) 2 2:=by
 let a:=b_rem.erase 1;have k:1::ₘa=b_rem:=cons_erase b8
 have ay:a.card+1=b_rem.card:=by have:=congrArg Multiset.card k;simp only [card_cons] at this;omega
 have az:1+a.sum=b_rem.sum:=by have:=congrArg Multiset.sum k;simp only [sum_cons] at this;omega
 have b0:((1::ₘa)+c_rem).gcd=1 :=
  _M (mem_add.mpr (Or.inl (mem_cons_self 1 a)))
 have m:(1::ₘa).card+c_rem.card - 1=b_rem.card+c_rem.card - 1:=by simp only [card_cons];omega
 have b9:_Z (d - 2) (1::ₘa) c_rem:=by
  apply _L ((1::ₘa).card+c_rem.card) rfl
    (by simp) ai
  · intro x hx;exact ab x (k ▸ hx)
  · exact ac
  · rw [k];omega
  · omega
  · rw [b0,one_mul,m];omega
 rcases b9 with ⟨l,h,av,g,ae,am,b4,an,a6,ao,ap,_⟩;rcases _d (a6 ▸ mem_cons_self 1 a) with ⟨b5,aw⟩;rcases ap b5 with ⟨c,aq,ar⟩
 have n:oL h c=1:=by rw [← _a aq,aw]
 have i:h c=c:=(_s h c).mp n
 have a3:oL l (h c)=b_rem.card+c_rem.card - 1:=by rw [← _a ar,b4,m]
 have hW:=_bB ae am c;rcases hW with ⟨af,as,j,r,a7,ax,ah,_,_,_,_⟩;let f:=_f l*swap (h c).succ 0;let e:=_f h*swap c.succ 0;let o:=_f av
 have u:fullCycleType f =
    (b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
  change fullCycleType f + {oL l (h c)}=fullCycleType l + {oL l (h c)+1} at j;rw [a3,an,m] at j
  have b1:d - 2 - (b_rem.card+c_rem.card - 1)=d - (b_rem.card+c_rem.card+1):=by omega
  have b2:b_rem.card+c_rem.card - 1+1=b_rem.card+c_rem.card:=by omega
  rw [b1,b2] at j
  have b:fullCycleType f + {b_rem.card+c_rem.card - 1} =
     ((b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
     {b_rem.card+c_rem.card - 1}:=by
    calc fullCycleType f + {b_rem.card+c_rem.card - 1}
      = ((b_rem.card+c_rem.card - 1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=j
     _=((b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card - 1}:=_P _ _ _
  exact add_right_cancel b
 have v:fullCycleType e=2::ₘa:=by
  change fullCycleType e + {oL h c}=fullCycleType h + {oL h c + 1} at r;rw [n,a6] at r
  have b:fullCycleType e + {1}=(2::ₘa)+{1}:=by
    calc fullCycleType e + {1}=(1::ₘa)+{2}:=r
     _=(2::ₘa)+{1}:=_P _ _ _
  exact add_right_cancel b
 have w:fullCycleType o=1::ₘc_rem:=by change fullCycleType o=fullCycleType av + {1} at a7;rw [a7,ao,_D]
 have p:e 0=c.succ:=by simp only [e,mul_apply,swap_apply_right,_p,i]
 have q:oL f (e 0)=b_rem.card+c_rem.card:=by
  rw [p]
  have aj:f=_f l*swap c.succ 0:=by simp only [f,i]
  rw [aj,_N (_f l) (_b l c), _m,_C]
  rw [i] at a3;omega
 have hB:=_b7 af as 0;rcases hB with ⟨ag,au,s,a8,t,_,_,_,_,a9,aa⟩;let a4:=_f f*swap (e 0).succ 0;let ad:=_f e;let z:=swap (0:Fin (d - 2+1)).succ 0*_f o
 have a0:fullCycleType a4 =
    (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
  change fullCycleType a4 + {oL f (e 0)}=fullCycleType f + {oL f (e 0)+1} at s;rw [q,u] at s
  have b:fullCycleType a4 + {b_rem.card+c_rem.card} =
     ((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
     {b_rem.card+c_rem.card}:=by
    calc fullCycleType a4 + {b_rem.card+c_rem.card}
      = ((b_rem.card+c_rem.card)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card+1}:=s
     _=((b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1) +
       {b_rem.card+c_rem.card}:=_P _ _ _
  exact add_right_cancel b
 have a1:fullCycleType ad=2::ₘb_rem:=by change fullCycleType ad=fullCycleType e + {1} at a8;rw [a8,v,← k,_D,cons_swap]
 have a2:fullCycleType z=2::ₘc_rem:=by
  change fullCycleType z + {oL o 0}=fullCycleType o + {oL o 0+1} at t;rw [ah,w] at t
  have b:fullCycleType z + {1}=(2::ₘc_rem)+{1}:=by
    calc fullCycleType z + {1}=(1::ₘc_rem)+{2}:=t
     _=(2::ₘc_rem)+{1}:=_P _ _ _
  exact add_right_cancel b
 have ak:oL ad (0:Fin (d - 2+1)).succ=2:=by have:=(aa 0).1;rw [this,ax,n]
 have al:oL z (0:Fin (d - 2+1)).succ=2:=by have:=(a9 0 (SameCycle.refl o 0)).1;rw [this,ah]
 have b3:d - 2+1+1=d:=by omega
 apply _bR b3;refine ⟨a4,ad,z,(0:Fin (d - 2+1)).succ,ag,au,?_,a1,a2,ak,al⟩
 have a5:(2::ₘb_rem).card+(2::ₘc_rem).card - 1=b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
 rw [a5,show d - 2+1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
 exact a0
private lemma _aK:∀ (d:ℕ) {w v:ℕ} {b_rem c_rem:Multiset ℕ}, 3≤ b_rem.card+c_rem.card+1→1≤ w→1≤ v→3≤ w+v→(∀ x ∈ b_rem,0< x)→(∀ y ∈ c_rem,0< y)→ w+b_rem.sum=d→ v+c_rem.sum=d→ b_rem.card+c_rem.card+1≤ d→(1 ∈ b_rem∨1 ∈ c_rem)→ _V d (w::ₘb_rem) (v::ₘc_rem) w v:=by
 intro d
 induction d using Nat.strong_induction_on with
 | h d ih =>
  intro w v b_rem c_rem bu hw1 hv1 hwv3 c e n o bp h1
  by_cases b5:w=1
  · subst b5
    exact _bM (by omega) bu c e n o bp h1
  by_cases b6:v=1
  · subst b6
    exact _bT (_bM (by omega) (by omega) e c o n
      (by omega) h1.symm)
  have bg:2≤ w:=by omega
  have bh:2≤ v:=by omega
  by_cases af:∀ x ∈ b_rem,x=1
  · exact _bk bg bh c e n o bp h1 af
  by_cases ag:∀ y ∈ c_rem,y=1
  · exact _bT (_bk bh bg e c o n
      (by omega) h1.symm ag)
  push Not at af ag;rcases af with ⟨a6,i,b7⟩;rcases ag with ⟨a7,j,b8⟩
  have ax:2≤ a6:=by have:=c a6 i;omega
  have ay:2≤ a7:=by have:=e a7 j;omega
  have an:b_rem≠0:=_y i;have ao:c_rem≠0:=_y j
  have bt:4≤ b_rem.card+c_rem.card+1:=by
    rcases h1 with bd|be
    · have bk:a6≠1:=by omega
      have ap:a6 ∈ b_rem.erase 1:=(mem_erase_of_ne bk).mpr i
      have bw:2≤ b_rem.card:=by have bl:=congrArg Multiset.card (cons_erase bd);simp only [card_cons] at bl;have bx:=card_pos.mpr (_y ap);omega
      have bz:1≤ c_rem.card:=card_pos.mpr ao;omega
    · have bk:a7≠1:=by omega
      have ap:a7 ∈ c_rem.erase 1:=(mem_erase_of_ne bk).mpr j
      have bz:2≤ c_rem.card:=by have bl:=congrArg Multiset.card (cons_erase be);simp only [card_cons] at bl;have bx:=card_pos.mpr (_y ap);omega
      have bw:1≤ b_rem.card:=card_pos.mpr an;omega
  by_cases bo:b_rem.card+c_rem.card+1< d
  ·
    by_cases hwv5:5≤ w+v
    ·
      have aq:_V (d - 1) ((w - 1)::ₘb_rem) ((v - 1)::ₘc_rem) (w - 1) (v - 1) :=
        ih (d - 1) (by omega) bu (by omega) (by omega) (by omega) c e
          (by omega) (by omega) (by omega) h1
      rcases aq with ⟨z,l,m,b,a0,ah,ai,aj,a1,ar,as⟩;have hA:=_bd a0 ah b;rcases hA with ⟨a2,ak,a3,a4,q,_,au,_,av⟩
      have a8:((w - 1)::ₘb_rem).card+((v - 1)::ₘc_rem).card - 1 =
          b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
      have a9:(w::ₘb_rem).card+(v::ₘc_rem).card - 1 =
          b_rem.card+c_rem.card+1:=by simp only [card_cons];omega
      have aa:fullCycleType (swap b.succ 0*_f z*swap b.succ 0) =
          (b_rem.card+c_rem.card+1)::ₘMultiset.replicate (d - (b_rem.card+c_rem.card+1)) 1:=by
        rw [a3,ai,a8]
        have bm:d - (b_rem.card+c_rem.card+1)=(d - 1 - (b_rem.card+c_rem.card+1))+1:=by omega
        rw [bm,replicate_add,Multiset.replicate_one,cons_add]
      have ab:fullCycleType (swap b.succ 0*_f l)=w::ₘb_rem:=by
        rw [ar,aj,show w - 1+1=w by omega] at a4
        have f:fullCycleType (swap b.succ 0*_f l)+{w - 1}=(w::ₘb_rem)+{w - 1}:=by
          calc fullCycleType (swap b.succ 0*_f l)+{w - 1}
              = ((w - 1)::ₘb_rem)+{w}:=a4
            _=(w::ₘb_rem)+{w - 1}:=_P _ _ _
        exact add_right_cancel f
      have ac:fullCycleType (_f m*swap b.succ 0)=v::ₘc_rem:=by
        rw [as,a1,show v - 1+1=v by omega] at q
        have f:fullCycleType (_f m*swap b.succ 0)+{v - 1}=(v::ₘc_rem)+{v - 1}:=by
          calc fullCycleType (_f m*swap b.succ 0)+{v - 1}
              = ((v - 1)::ₘc_rem)+{v}:=q
            _=(v::ₘc_rem)+{v - 1}:=_P _ _ _
        exact add_right_cancel f
      have b0:d - 1+1=d:=by omega
      apply _bR b0
      refine ⟨swap b.succ 0*_f z*swap b.succ 0,swap b.succ 0*_f l, _f m*swap b.succ 0,b.succ,a2,ak,?_,ab,ac,?_,?_⟩
      · rw [a9,show d - 1+1 - (b_rem.card+c_rem.card+1)=d - (b_rem.card+c_rem.card+1) by omega]
        exact aa
      · have:=(au b (SameCycle.refl l b)).1;rw [this,ar];omega
      · have:=(av b (SameCycle.refl m b)).1;rw [this,as];omega
    ·
      have b1:w=2:=by omega
      have b2:v=2:=by omega
      subst b1;subst b2;rcases h1 with bd|be
      · exact _bS bt ao bd c e n o bp
      · exact _bT (_bS (by omega) an be e c
          o n (by omega))
  ·
    have c0:d=b_rem.card+c_rem.card+1:=by omega
    have p:∀ {w' v':ℕ} {br cr:Multiset ℕ},
        2≤ w'→2≤ v'→4≤ br.card+cr.card+1 →
        d=br.card+cr.card+1 →
        (∀ x ∈ br,0< x)→(∀ y ∈ cr,0< y) →
        w'+br.sum=d→ v'+cr.sum=d →
        1 ∈ br→(∃ y ∈ cr,2≤ y) →
        _V d (w'::ₘbr) (v'::ₘcr) w' v':=by
      intro w' v' br cr hw'2 hv'2 hf'4 hdf' bb bc hbs' hcs' bq ⟨yb,hyb_mem,hyb2⟩;let k:=br.erase 1;let g:=(yb - 1)::ₘ(cr.erase yb);have ad:1::ₘk=br:=cons_erase bq;have ae:yb::ₘ(cr.erase yb)=cr:=cons_erase hyb_mem
      have b9:k.card+1=br.card:=by have:=congrArg Multiset.card ad;simp only [card_cons] at this;omega
      have ba:g.card=cr.card:=by have:=congrArg Multiset.card ae;simp only [g,card_cons] at this ⊢;omega
      have bi:1+k.sum=br.sum:=by have:=congrArg Multiset.sum ad;simp only [sum_cons] at this;omega
      have bj:g.sum+1=cr.sum:=by have:=congrArg Multiset.sum ae;simp only [g,sum_cons] at this ⊢;omega
      have b3:1 ∈ k∨1 ∈ g:=by
        by_contra hno1
        push Not at hno1
        have a5:∀ {s:Multiset ℕ},(∀ x ∈ s,2≤ x)→2*s.card≤ s.sum:=by
          intro s hs
          induction s using induction_on with
          | empty=>simp
          | cons a t iht =>
            simp only [card_cons,sum_cons];have ha:=hs a (mem_cons_self _ _);have ht:=iht (fun x hx=>hs x (mem_cons_of_mem hx));omega
        have hsb2:2*k.card≤ k.sum:=a5 (fun x hx=>by
          have hxp:=bb x (mem_of_mem_erase hx);have hx1:x≠1:=fun h=>hno1.1 (h ▸ hx)
          omega)
        have hsc2:2*g.card≤ g.sum:=a5 (fun y hy=>by
          have hyp:0< y:=by
            rcases mem_cons.mp hy with rfl|bs
            · omega
            · exact bc y (mem_of_mem_erase bs)
          have hy1:y≠1:=fun h=>hno1.2 (h ▸ hy)
          omega)
        omega
      have aq:_V (d - 1) (w'::ₘk) (v'::ₘg) w' v':=by
        apply ih (d - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
        · intro x hx;exact bb x (mem_of_mem_erase hx)
        · intro y hy;rcases mem_cons.mp hy with rfl|bs
          · omega
          · exact bc y (mem_of_mem_erase bs)
        · omega
        · omega
        · omega
        · exact b3
      rcases aq with ⟨z,l,m,r,a0,ah,ai,aj,a1,c1,bv⟩
      have a8:(w'::ₘk).card+(v'::ₘg).card - 1=d - 1:=by simp only [card_cons];omega
      have u:fullCycleType z={d - 1}:=by rw [ai,a8,Nat.sub_self,replicate_zero];rfl
      have al:fullCycleType m=oL m r::ₘ(yb - 1)::ₘ(cr.erase yb):=by rw [bv,a1]
      rcases _t m r al with ⟨b,az,bf⟩;have b4:oL z (l b)=d - 1:=_A u (l b);have hB:=_b7 a0 ah b;rcases hB with ⟨a2,ak,a3,a4,q,_,_,_,am,_,aw⟩
      have aa:fullCycleType (_f z*swap (l b).succ 0)={d}:=by
        rw [b4,u] at a3
        have bn:d - 1+1=d:=by omega
        have f:fullCycleType (_f z*swap (l b).succ 0)+{d - 1}={d}+{d - 1}:=by
          calc fullCycleType (_f z*swap (l b).succ 0)+{d - 1}
              = {d - 1}+{d - 1+1}:=a3
            _={d}+{d - 1}:=by rw [bn,add_comm]
        exact add_right_cancel f
      have ab:fullCycleType (_f l)=w'::ₘbr:=by rw [a4,aj,← ad,_D,cons_swap]
      have ac:fullCycleType (swap b.succ 0*_f m)=v'::ₘcr:=by
        rw [bf,a1,show yb - 1+1=yb by omega] at q
        have f:fullCycleType (swap b.succ 0*_f m)+{yb - 1} =
            (v'::ₘcr)+{yb - 1}:=by
          calc fullCycleType (swap b.succ 0*_f m)+{yb - 1}
              = (v'::ₘ(yb - 1)::ₘcr.erase yb)+{yb}:=q
            _=v'::ₘ(((yb - 1)::ₘcr.erase yb)+{yb}):=by rw [cons_add]
            _=v'::ₘ((yb::ₘcr.erase yb)+{yb - 1}):=by rw [_P]
            _=(v'::ₘcr)+{yb - 1}:=by rw [ae,cons_add]
        exact add_right_cancel f
      have b0:d - 1+1=d:=by omega
      apply _bR b0
      refine ⟨_f z*swap (l b).succ 0,_f l,swap b.succ 0*_f m,r.succ, a2,ak,?_,ab,ac,?_,?_⟩
      · have a9:(w'::ₘbr).card+(v'::ₘcr).card - 1=d:=by simp only [card_cons];omega
        rw [a9,show d - 1+1 - d=0 by omega,replicate_zero];exact aa
      · rw [(aw r).1,c1]
      · rw [(am r (fun h=>az h.symm)).1,bv]
    rcases h1 with bd|be
    · exact p bg bh bt c0 c e n o bd ⟨a7,j,ay⟩
    · exact _bT (p bh bg (by omega) (by omega) e c
        o n be ⟨a6,i,ax⟩)
private def _O {d:ℕ}:List (List (Fin d))→ Perm (Fin d)
 | []=>1
 | l :: ls=>l.formPerm*_O ls
private lemma _cm {d:ℕ} (L:List (List (Fin d))) (x:Fin d) (a:_O L x≠ x):∃ l ∈ L,x ∈ l:=by
 induction L with
 | nil=>simp [_O] at a
 | cons l ls ih =>
  by_cases b:_O ls x=x
  · refine ⟨l,by simp,?_⟩
    by_contra hnot
    have hl:l.formPerm x≠ x:=by simpa [_O,mul_apply,b] using a
    exact hl (List.formPerm_apply_of_notMem hnot)
  · rcases ih b with ⟨l',hl',hxl'⟩;exact ⟨l',List.mem_cons_of_mem _ hl',hxl'⟩
private lemma _H {d:ℕ} (L:List (List (Fin d))) (b:∀ l ∈ L,l.Nodup) (g:∀ l ∈ L,2≤ l.length) (c:L.Pairwise (fun l1 l2=>∀ x ∈ l1,x ∉ l2)):(_O L).cycleType=(L.map List.length:Multiset ℕ):=by
 induction L with
 | nil=>simp [_O]
 | cons l ls ih =>
  rw [pairwise_cons] at c
  have e:l.Nodup:=b l (by simp)
  have f:2≤ l.length:=g l (by simp)
  have a:Equiv.Perm.Disjoint l.formPerm (_O ls):=by
   intro x
   by_cases hx:x ∈ l
   · right;by_contra hne;rcases _cm ls x hne with ⟨l',hl',hxl'⟩;exact c.1 l' hl' x hx hxl'
   · left;exact List.formPerm_apply_of_notMem hx
  have i:l.formPerm.cycleType={l.length}:=by
   have hc:=(List.isCycle_formPerm e f).cycleType
   have h:l.formPerm.support.card=l.length:=by
     rw [List.support_formPerm_of_nodup l e
      (by intro x hx;have:=congrArg List.length hx;simp at this;omega)]
     exact List.toFinset_card_of_nodup e
   rw [hc,h]
  have j:=ih (fun l' hl'=>b l' (List.mem_cons_of_mem _ hl'))
   (fun l' hl'=>g l' (List.mem_cons_of_mem _ hl')) c.2
  simp only [_O,a.cycleType_mul,i,j,map_cons, singleton_add]
  rfl
private lemma _b9 {d:ℕ} {x y z:Perm (Fin d)}
  (p:x*y*z=1) (a6:Transitive x y z)
  {u v:Fin d} (q:¬ y.SameCycle u v) (r:¬ z.SameCycle u v) :
  let t:=swap u v;let y':=y*t;let z':=t*z
  x*y'*z'=1∧Transitive x y' z' ∧
  fullCycleType y'+{oL y u,oL y v}=fullCycleType y+{oL y u+oL y v} ∧
  fullCycleType z'+{oL z u,oL z v}=fullCycleType z+{oL z u+oL z v}:=by
 intro t y' z'
 have h:x*y'*z'=1:=by
  calc x*(y*t)*(t*z)=x*y*(t*t)*z:=by group
   _=x*y*z:=by simp [t]
   _=1:=p
 have w:Transitive x y' z':=by
  rw [_B h];have l:=(_B p).mp a6;let G':=Subgroup.closure ({y',z'}:Set (Perm (Fin d)))
  have a7:y' ∈ G':=subset_closure (by simp)
  have a8:z' ∈ G':=subset_closure (by simp)
  have c:∀ a b:Fin d,y.SameCycle a b→∃ g ∈ G',g a=b:=by
   intro a b o
   have a0:y'.SameCycle a b:=by
     by_cases m:y.SameCycle u a
     · have a1:y.SameCycle u b:=m.trans o;have h1:=(_l y q a).mpr (Or.inl m);have h2:=(_l y q b).mpr (Or.inl a1);exact h1.symm.trans h2
     · by_cases n:y.SameCycle v a
       · have a2:y.SameCycle v b:=n.trans o;have h1:=(_l y q a).mpr (Or.inr n);have h2:=(_l y q b).mpr (Or.inr a2);exact h1.symm.trans h2
       · exact (_ak y m n).mpr o
   rcases a0 with ⟨k,hk⟩;exact ⟨y' ^ k,zpow_mem G' a7 k,hk⟩
  have e:∀ a b:Fin d,z.SameCycle a b→∃ g ∈ G',g a=b:=by
   intro a b o
   have a0:z'.SameCycle a b:=by
     by_cases m:z.SameCycle u a
     · have a1:z.SameCycle u b:=m.trans o;have h1:=(_j z r a).mpr (Or.inl m);have h2:=(_j z r b).mpr (Or.inl a1);exact h1.symm.trans h2
     · by_cases n:z.SameCycle v a
       · have a2:z.SameCycle v b:=n.trans o;have h1:=(_j z r a).mpr (Or.inr n);have h2:=(_j z r b).mpr (Or.inr a2);exact h1.symm.trans h2
       · exact (_F z m n).mpr o
   rcases a0 with ⟨k,hk⟩;exact ⟨z' ^ k,zpow_mem G' a8 k,hk⟩
  intro i j;rcases l i j with ⟨g0,a9,rfl⟩
  induction a9 using closure_induction generalizing i with
  | mem s hs =>
   simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl
   · exact c i (s i) ⟨1,by simp⟩
   · exact e i (s i) ⟨1,by simp⟩
  | one=>exact ⟨1,G'.one_mem,rfl⟩
  | mul f1 f2 _ _ ih1 ih2 =>
   rcases ih2 i with ⟨g2,aa,a3⟩;rcases ih1 (f2 i) with ⟨g1,ab,a4⟩
   exact ⟨g1*g2,G'.mul_mem ab aa,by rw [mul_apply,a3,a4];rfl⟩
  | inv f _ ih =>
   rcases ih (f⁻¹ i) with ⟨g,hg,a5⟩;rw [_E] at a5;exact ⟨g⁻¹,G'.inv_mem hg,(Perm.inv_eq_iff_eq).mpr a5.symm⟩
 exact ⟨h,w,_v y q,_R z r⟩
private def _aL (d f:ℕ) (b c:Multiset ℕ):Prop :=
 ∃ x y z:Perm (Fin d),
  x*y*z=1∧Transitive x y z ∧
  fullCycleType x=f::ₘMultiset.replicate (d - f) 1 ∧
  fullCycleType y=b∧fullCycleType z=c
private lemma _S {d d' f f':ℕ} {b c:Multiset ℕ} (hd:d=d') (hf:f=f') (hr:_aL d f b c):_aL d' f' b c:=by subst hd;subst hf;exact hr
private lemma _bj {d f:ℕ} {b c:Multiset ℕ} (hr:_aL d f b c):_aL d f c b:=by
 rcases hr with ⟨x,y,z,a,e,g,h,i⟩
 rcases _aA ⟨x,y,z,g,h,i,a,e⟩ with
  ⟨x',y',z',hfx',hfy',hfz',hxyz',htr'⟩
 exact ⟨x',y',z',hxyz',htr',hfx',hfy',hfz'⟩
private lemma _a5 {d:ℕ} {b c:Multiset ℕ} (ht:_Z d b c):_aL d (b.card+c.card - 1) b c:=by rcases ht with ⟨x,y,z,_,a,e,_,f,g,h,_,_⟩;exact ⟨x,y,z,a,e,f,g,h⟩
private lemma _bQ {d f:ℕ} {x:Perm (Fin d)} {g:Fin d} (n:2≤ f) (o:fullCycleType x=f::ₘMultiset.replicate (d - f) 1) (hg:oL x g=f) (w:Fin d) (hn:¬ x.SameCycle g w):x w=w:=by
 have e:x.cycleType={f}:=by
  have h1:=congrArg (Multiset.filter (2≤ ·)) o
  have j:(fullCycleType x).filter (2≤ ·)=x.cycleType:=by
   simp only [fullCycleType,Multiset.filter_add]
   have p:x.cycleType.filter (2≤ ·)=x.cycleType :=
    Multiset.filter_eq_self.mpr (fun m hm=>two_le_of_mem_cycleType hm)
   have h:(Multiset.replicate (d - x.cycleType.sum) 1).filter (2≤ ·)=0:=by
    ext m;simp only [count_filter,count_replicate,Multiset.count_zero]
    split_ifs <;> omega
   rw [p,h,add_zero]
  have k:(f::ₘMultiset.replicate (d - f) 1).filter (2≤ ·)={f}:=by
   rw [filter_cons_of_pos _ n]
   have h:(Multiset.replicate (d - f) 1).filter (2≤ ·)=0:=by
    ext m;simp only [count_filter,count_replicate,Multiset.count_zero]
    split_ifs <;> omega
   rw [h];rfl
  rw [j,k] at h1;exact h1
 have a:x.support.card=f:=by rw [← Perm.sum_cycleType,e];simp
 have l:_w x g ⊆ x.support:=by intro v hv;rw [Perm.mem_support];intro i;have q:x.SameCycle g v:=_k.mp hv;have hov:oL x v=1:=(_s x v).mpr i;have:=_a q;omega
 have c:_w x g=x.support :=
  Finset.eq_of_subset_of_card_le l (by rw [a];exact le_of_eq hg.symm)
 by_contra hne
 have b:w ∈ x.support:=Perm.mem_support.mpr hne;rw [← c,_k] at b;exact hn b
private lemma _b4 {d:ℕ} (p:Perm (Fin d)):(fullCycleType p).sum=d:=by have hle:=_aQ p;simp only [fullCycleType,sum_add,sum_replicate,smul_eq_mul,mul_one];omega
private lemma _bV {d:ℕ} (p:Perm (Fin d)):∀ m ∈ fullCycleType p,0< m:=by
 intro m hm;simp only [fullCycleType,mem_add,mem_replicate] at hm;rcases hm with h|⟨_,rfl⟩
 · have:=two_le_of_mem_cycleType h;omega
 · omega
private lemma _cy {d f:ℕ} {x y z:Perm (Fin d)} {g:Fin d} (q:x*y*z=1) (aa:Transitive x y z) (ab:2≤ f) (ac:fullCycleType x=f::ₘMultiset.replicate (d - f) 1) (hg:oL x g=f) (hy2:2≤(fullCycleType y).card) (u:Fin d):∃ e:Fin d,y.SameCycle u e∧x.SameCycle g (y e):=by
 by_contra hnone
 push Not at hnone
 have r:z⁻¹ = x*y:=by
  calc z⁻¹ = (x*y*z)*z⁻¹ := by rw [q,one_mul]
    _=x*y:=by group
 have ad:∀ e:Fin d,y.SameCycle u e→ z⁻¹ e=y e:=by intro e he;have a2:x (y e)=y e:=_bQ ab ac hg (y e) (hnone e he);rw [r,mul_apply,a2]
 have j:∀ a:Fin d,a ∈ _w y u↔y a ∈ _w y u:=by
  intro a;simp only [_k]
  exact ⟨fun h=>h.trans ⟨1,rfl⟩,fun h=>h.trans ⟨-1,by simp⟩⟩
 have k:(_w y u).image (⇑z⁻¹) ⊆ _w y u:=by intro b hb;rcases mem_image.mp hb with ⟨a,ha,rfl⟩;rw [ad a (_k.mp ha)];exact (j a).mp ha
 have i:(_w y u).image (⇑z⁻¹)=_w y u :=
  Finset.eq_of_subset_of_card_le k (by rw [card_image_of_injective _ z⁻¹.injective])
 have l:∀ a:Fin d,a ∈ _w y u↔z a ∈ _w y u:=by
  intro a;constructor
  · intro ha;have a3:a ∈ (_w y u).image (⇑z⁻¹):=i.symm ▸ ha;rcases mem_image.mp a3 with ⟨b,hb,ah⟩
    have ae:z a=b:=by rw [← ah,_E z]
    rw [ae];exact hb
  · intro ag;have h1:z⁻¹ (z a) ∈ (_w y u).image (⇑z⁻¹):=Finset.mem_image_of_mem (⇑z⁻¹) ag;rw [_T z,i] at h1;exact h1
 have a4:∀ v:Fin d,v ∈ _w y u:=by
  intro v;rcases (_B q).mp aa u v with ⟨p,hp,rfl⟩
  have t:∀ a:Fin d,a ∈ _w y u→ p a ∈ _w y u:=by
    induction hp using closure_induction with
    | mem s hs =>
     intro a ha;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl
     · exact (j a).mp ha
     · exact (l a).mp ha
    | one=>intro a ha;exact ha
    | mul f1 f2 _ _ ih1 ih2 =>
     intro a ha;rw [mul_apply];exact ih1 (f2 a) (ih2 a ha)
    | inv f _ ih =>
     intro a ha
     have a5:(_w y u).image (⇑f)=_w y u :=
       Finset.eq_of_subset_of_card_le
        (fun b hb=>by rcases mem_image.mp hb with ⟨c,hc,rfl⟩;exact ih c hc)
        (by rw [card_image_of_injective _ f.injective])
     have a3:a ∈ (_w y u).image (⇑f):=a5.symm ▸ ha;rcases mem_image.mp a3 with ⟨c,hc,ai⟩
     have af:f⁻¹ a=c:=by rw [← ai,_T f]
     rw [af];exact hc
  exact t u (_b0 y u)
 have w:oL y u=d:=by have a0:_w y u=Finset.univ:=Finset.eq_univ_iff_forall.mpr a4;simp [oL,a0]
 have n:d ∈ fullCycleType y:=by have a1:=_X y u;rw [w] at a1;exact a1
 obtain ⟨rest,hrest⟩:=exists_cons_of_mem n;have a6:(d::ₘrest).sum=d:=hrest ▸ _b4 y;rw [sum_cons] at a6
 have o:rest=0:=by
  by_contra hne
  rcases exists_mem_of_ne_zero hne with ⟨m,hm⟩
  have a7:0< m:=_bV y m (by rw [hrest];exact mem_cons_of_mem hm)
  have a9:m≤ rest.sum:=le_sum_of_mem hm;omega
 have a8:(fullCycleType y).card=1:=by rw [hrest,o];simp
 omega
private lemma _a8 {d:ℕ} [NeZero d] {x y z:Perm (Fin d)} (a:∀ k:Fin d,(x ^ k.val) 0=k):Transitive x y z:=by
 let G:=Subgroup.closure ({x,y,z}:Set (Perm (Fin d)))
 have hx:x ∈ G:=subset_closure (by simp)
 intro i j;refine ⟨x ^ j.val*(x ^ i.val)⁻¹,G.mul_mem (G.pow_mem hx j.val) (G.inv_mem (G.pow_mem hx i.val)),?_⟩;rw [mul_apply]
 have b:(x ^ i.val)⁻¹ i=0:=by
  calc (x ^ i.val)⁻¹ i=(x ^ i.val)⁻¹ ((x ^ i.val) 0):=by rw [a i]
   _=0:=_T (x ^ i.val) 0
 rw [b,a j]
private lemma _ap {d:ℕ} {p:Perm (Fin d)} {u:Fin d} (c:p u≠ u) (h2:p (p u)=u):oL p u=2:=by
 have a:_w p u={u,p u}:=by
  ext v
  simp only [_k,mem_insert,Finset.mem_singleton];constructor
  · rintro ⟨k,rfl⟩
    have b:∀ m : ℤ,(p ^ m) u=u∨(p ^ m) u=p u:=by
      intro m;have e:p⁻¹ u=p u:=(Perm.inv_eq_iff_eq).mpr h2.symm
      induction m using Int.induction_on with
      | zero=>exact Or.inl rfl
      | succ n ih =>
       rw [add_comm,zpow_add,zpow_one,mul_apply]
       rcases ih with h|h <;> rw [h]
       · exact Or.inr rfl
       · exact Or.inl h2
      | pred n ih =>
       rw [sub_eq_neg_add,zpow_add,zpow_neg_one,mul_apply]
       rcases ih with h|h <;> rw [h]
       · exact Or.inr e
       · exact Or.inl (_T p u)
    exact b k
  · rintro (hv|hv)
    · rw [hv]
    · rw [hv];exact ⟨1,by simp⟩
 simp only [oL,a,Finset.card_pair c.symm]
private def _J (d f:ℕ) (b c:Multiset ℕ) (w v:ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
  x*y*z=1∧Transitive x y z ∧
  fullCycleType x=f::ₘMultiset.replicate (d - f) 1 ∧
  fullCycleType y=b∧fullCycleType z=c ∧
  oL y u=w∧oL z u=v
private lemma _u {d d' f f':ℕ} {b c:Multiset ℕ} {w v:ℕ} (hd:d=d') (hf:f=f') (hr:_J d f b c w v):_J d' f' b c w v:=by subst hd;subst hf;exact hr
private lemma _W {d f:ℕ} {b c:Multiset ℕ} {w v:ℕ} (hr:_J d f b c w v):_J d f c b v w:=by
 rcases hr with ⟨x,y,z,u,h,k,l,m,n,o,q⟩
 have a:x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
  calc x⁻¹ * z⁻¹ * y⁻¹ = (y*z*x)⁻¹ := by group
   _=(x⁻¹ * (x*y*z)*x)⁻¹ := by group
   _=1:=by rw [h];group
 have e:Transitive x⁻¹ z⁻¹ y⁻¹ := by
  have g:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
     Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
   rw [closure_le];intro s hs;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl|rfl
   · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
  intro i j;rcases k i j with ⟨p,hp,r⟩;exact ⟨p,g hp,r⟩
 exact ⟨x⁻¹,z⁻¹,y⁻¹,u,a,e,by rw [_z,l],
  by rw [_z,n],by rw [_z,m],
  by rw [_ce,q],by rw [_ce,o]⟩
private lemma _aX {d:ℕ} {b c:Multiset ℕ} {w v:ℕ} (ht:_V d b c w v):_J d (b.card+c.card - 1) b c w v:=by rcases ht with ⟨x,y,z,u,a,e,f,g,h,i,j⟩;exact ⟨x,y,z,u,a,e,f,g,h,i,j⟩
private lemma _bq {d f v:ℕ} {cr:Multiset ℕ} (hr:_aL d f {d} (v::ₘcr)):_J d f {d} (v::ₘcr) d v:=by rcases hr with ⟨x,y,z,a,e,g,b,c⟩;rcases _d (c ▸ mem_cons_self v cr) with ⟨u,hu⟩;exact ⟨x,y,z,u,a,e,g,b,c,_A b u,hu⟩
private lemma _af {d f:ℕ} {x y z:Perm (Fin d)} {g:Fin d} (j:x*y*z=1) (a1:Transitive x y z) (hf1:1≤ f) (a2:fullCycleType x=f::ₘMultiset.replicate (d - f) 1) (hg:oL x g=f) (u:Fin d):∃ e:Fin d,y.SameCycle u e∧x.SameCycle g (y e):=by
 by_cases a9:2≤(fullCycleType y).card
 · have a4:2≤ f:=by
    by_contra hlt
    have k:f=1:=by omega
    have a5:x=1:=Equiv.ext fun v=>by
     have i:=_X x v;rw [a2,k] at i
     have a6:oL x v=1:=by
      rcases mem_cons.mp i with h|h
      · exact h
      · exact (mem_replicate.mp h).2
     exact (_s x v).mp a6
    have a7:z=y⁻¹ := by rw [a5,one_mul] at j;exact eq_inv_of_mul_eq_one_right j
    have r:∀ a b:Fin d,y.SameCycle a b:=by
     intro a b;rcases (_B j).mp a1 a b with ⟨p,hp,rfl⟩
     induction hp using closure_induction generalizing a with
     | mem s hs =>
      simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl
      · exact ⟨1,by simp⟩
      · rw [a7];exact ⟨-1,by simp⟩
     | one=>exact SameCycle.refl _ _
     | mul f1 f2 _ _ ih1 ih2=>exact (ih2 a).trans (ih1 (f2 a))
     | inv f _ ih =>
      have h:=(ih (f⁻¹ a)).symm;rw [_E] at h;exact h
    have l:oL y u=d:=by have hu:_w y u=Finset.univ:=Finset.eq_univ_iff_forall.mpr (fun v=>_k.mpr (r u v));simp [oL,hu]
    have n:d ∈ fullCycleType y:=by have h:=_X y u;rw [l] at h;exact h
    obtain ⟨rest,hrest⟩:=exists_cons_of_mem n;have o:(d::ₘrest).sum=d:=hrest ▸ _b4 y;rw [sum_cons] at o
    have q:rest=0:=by
     by_contra hne
     rcases exists_mem_of_ne_zero hne with ⟨m,hm⟩;have t:=_bV y m (hrest ▸ mem_cons_of_mem hm);have a3:=le_sum_of_mem hm;omega
    have w:(fullCycleType y).card=1:=by rw [hrest,q];simp
    omega
   exact _cy j a1 a4 a2 hg a9 u
 · have a0:1≤(fullCycleType y).card :=
    card_pos.mpr (_y (_X y u))
   have a8:(fullCycleType y).card=1:=by omega
   rcases card_eq_one.mp a8 with ⟨m,hm⟩
   have o:m=d:=by have:=_b4 y;rw [hm,Multiset.sum_singleton] at this;exact this
   have l:oL y u=d:=by rw [o] at hm;exact _A hm u
   have c:_w y u=Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];exact l)
   refine ⟨y⁻¹ g,_k.mp (c ▸ mem_univ _),?_⟩;rw [_E]
private lemma _ag {d f:ℕ} {x y z:Perm (Fin d)} {g:Fin d} (a:x*y*z=1) (m:Transitive x y z) (n:1≤ f) (o:fullCycleType x=f::ₘMultiset.replicate (d - f) 1) (hg:oL x g=f) (u:Fin d):∃ e:Fin d,z.SameCycle u e∧x.SameCycle g (y e):=by
 have b:x⁻¹ * z⁻¹ * y⁻¹ = 1:=by
  calc x⁻¹ * z⁻¹ * y⁻¹ = (y*z*x)⁻¹ := by group
   _=(x⁻¹ * (x*y*z)*x)⁻¹ := by group
   _=1:=by rw [a];group
 have c:Transitive x⁻¹ z⁻¹ y⁻¹ := by
  have h:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
     Subgroup.closure ({x⁻¹,z⁻¹,y⁻¹}:Set (Perm (Fin d))):=by
   rw [closure_le];intro s hs;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl|rfl
   · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
   · exact inv_inv s ▸ Subgroup.inv_mem _ (subset_closure (by simp))
  intro i j;rcases m i j with ⟨p,hp,r⟩;exact ⟨p,h hp,r⟩
 have k:fullCycleType x⁻¹ = f::ₘMultiset.replicate (d - f) 1:=by rw [_z];exact o
 rcases _af b c n k (by rw [_ce];exact hg) u with ⟨e,hez,hex⟩
 have q:z⁻¹ = x*y:=by
  calc z⁻¹ = (x*y*z)*z⁻¹ := by rw [a,one_mul]
   _=x*y:=by group
 have l:x.SameCycle g (y e):=by
  rw [_a9,q,mul_apply] at hex
  exact hex.trans ⟨-1,by simp⟩
 exact ⟨e,(_a9 z u e).mp hez,l⟩
private lemma _cc {d:ℕ} {x y z:Perm (Fin d)}
   (b5:x*y*z=1) (c1:Transitive x y z)
   {a b:Fin d} (c2:a≠ b) (an:z a=b) (bi:z b=a) :
   let p0:Fin (d+2):=0;let p1:Fin (d+2):=(0:Fin (d+1)).succ;let a':Fin (d+2):=a.succ.succ;let b':Fin (d+2):=b.succ.succ;let x0:=_f (_f x);let y0:=_f (_f y);let z0:=_f (_f z);let x':=swap b' p0*swap a' p1*x0;let y':=y0*swap p0 p1;let z':=(swap b' p0*z0*swap b' p0)*swap b' p1
   x'*y'*z'=1∧Transitive x' y' z' ∧
   fullCycleType y'=2::ₘfullCycleType y ∧
   fullCycleType z'=2::ₘfullCycleType z ∧
   oL y' p0=2∧oL z' p0=2 ∧
   (∀ u:Fin d,oL y' u.succ.succ=oL y u) ∧
   (∀ u:Fin d,u≠ a→ u≠ b→ oL z' u.succ.succ=oL z u) ∧
   (x.SameCycle a b→ fullCycleType x'+{oL x a}=fullCycleType x+{oL x a+2}) ∧
   (¬ x.SameCycle a b →
     fullCycleType x'+{oL x a,oL x b}=fullCycleType x+{oL x a+1,oL x b+1}):=by
 intro p0 p1 a' b' x0 y0 z0 x' y' z';have l:p0≠ p1:=(Fin.succ_ne_zero _).symm;have o:a'≠ p0:=Fin.succ_ne_zero _;have a7:b'≠ p0:=Fin.succ_ne_zero _;have ad:a'≠ p1:=fun h=>Fin.succ_ne_zero a (Fin.succ_injective _ h);have p:b'≠ p1:=fun h=>Fin.succ_ne_zero b (Fin.succ_injective _ h);have e:a'≠ b':=fun h=>c2 (Fin.succ_injective _ (Fin.succ_injective _ h))
 have b6:x⁻¹ = y*z:=by
   calc x⁻¹ = x⁻¹ * (x*y*z):=by rw [b5,mul_one]
     _=y*z:=by group
 have ao:y'*z'=x0⁻¹ * swap a' p1*swap b' p0:=by
   apply Equiv.ext;intro v
   have h0:x0⁻¹ = y0*z0:=by simp only [x0,y0,z0,_d2,← _bz,b6]
   refine Fin.cases ?_ (fun v1=>Fin.cases ?_ (fun u => ?_) v1) v
   · show (y'*z') p0=(x0⁻¹ * swap a' p1*swap b' p0) p0
     simp only [mul_apply,y',z',h0, swap_apply_of_ne_of_ne a7.symm l,swap_apply_right, swap_apply_of_ne_of_ne e.symm p]
     have bk:z0 b'=a':=by simp only [z0,b',a',_p,bi]
     rw [bk,swap_apply_of_ne_of_ne e o,swap_apply_of_ne_of_ne o ad]
   · show (y'*z') p1=(x0⁻¹ * swap a' p1*swap b' p0) p1
     simp only [mul_apply,y',z',h0, swap_apply_right,swap_apply_left,swap_apply_of_ne_of_ne p.symm l.symm]
     have a8:z0 p0=p0:=_x _
     have ap:z0 a'=b':=by simp only [z0,a',b',_p,an]
     rw [a8,swap_apply_right,swap_apply_of_ne_of_ne a7 p,ap]
   · by_cases b2:u=a
     · subst b2
       show (y'*z') a'=(x0⁻¹ * swap a' p1*swap b' p0) a'
       simp only [mul_apply,y',z',h0, swap_apply_of_ne_of_ne e ad,swap_apply_of_ne_of_ne e o,swap_apply_left]
       have ap:z0 a'=b':=by simp only [z0,a',b',_p,an]
       have q:z0 p1=p1:=by simp only [z0,p1,_p,_x]
       rw [ap,swap_apply_left,swap_apply_left,q]
     · by_cases b3:u=b
       · subst b3
         show (y'*z') b'=(x0⁻¹ * swap a' p1*swap b' p0) b'
         simp only [mul_apply,y',z',h0, swap_apply_left,swap_apply_of_ne_of_ne p.symm l.symm, swap_apply_of_ne_of_ne o.symm l]
         have q:z0 p1=p1:=by simp only [z0,p1,_p,_x]
         have a8:z0 p0=p0:=_x _;rw [q,swap_apply_of_ne_of_ne p.symm l.symm,swap_apply_right,a8]
       · have bl:u.succ.succ≠ a':=fun h=>b2 (Fin.succ_injective _ (Fin.succ_injective _ h));have r:u.succ.succ≠ b':=fun h=>b3 (Fin.succ_injective _ (Fin.succ_injective _ h));have aq:u.succ.succ≠ p0:=Fin.succ_ne_zero _;have ae:u.succ.succ≠ p1:=fun h=>Fin.succ_ne_zero u (Fin.succ_injective _ h)
         have ar:(z u).succ.succ≠ b':=fun h=>by
          have:=Fin.succ_injective _ (Fin.succ_injective _ h);exact b2 (z.injective (this.trans an.symm))
         have af:(z u).succ.succ≠ p0:=Fin.succ_ne_zero _;have bm:(z u).succ.succ≠ p1:=fun h=>Fin.succ_ne_zero (z u) (Fin.succ_injective _ h)
         simp only [mul_apply,z0,y',z',h0, swap_apply_of_ne_of_ne r ae,swap_apply_of_ne_of_ne r aq, swap_apply_of_ne_of_ne bl ae,swap_apply_of_ne_of_ne ar af, swap_apply_of_ne_of_ne af bm,_p]
 have ak:x'*y'*z'=1:=by
   rw [mul_assoc,ao]
   calc (swap b' p0*swap a' p1*x0)*(x0⁻¹ * swap a' p1*swap b' p0)
       = swap b' p0*swap a' p1*(x0*x0⁻¹)*swap a' p1*swap b' p0:=by group
     _=swap b' p0*(swap a' p1*swap a' p1)*swap b' p0:=by simp [mul_assoc]
     _=1:=by simp
 have bn:Transitive x' y' z':=by
   rw [_B ak];have as:=(_B b5).mp c1;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d+2))))
   have bj:y' ∈ G:=subset_closure (by simp)
   have b4:z' ∈ G:=subset_closure (by simp)
   have t:z' p0=a':=by simp only [z',z0,p0,p1,a',b',mul_apply, swap_apply_of_ne_of_ne a7.symm l,swap_apply_right,_p,bi,swap_apply_of_ne_of_ne e o]
   have al:y' p0=p1:=by simp only [y',y0,mul_apply,swap_apply_left,p1,_p,_x]
   have b7:z' p1=b':=by simp only [z',z0,p0,p1,b',mul_apply,swap_apply_right,swap_apply_left,_x]
   have a9:z' a'=p0:=by simp only [z',z0,p0,p1,a',b',mul_apply, swap_apply_of_ne_of_ne e ad,swap_apply_of_ne_of_ne e o, _p,an,swap_apply_left]
   have b8:z' b'=p1:=by simp only [z',z0,p0,p1,b',mul_apply,swap_apply_left, swap_apply_of_ne_of_ne p.symm l.symm,_x,_p]
   have am:∀ u:Fin d,
       (∃ g ∈ G,g u.succ.succ=(y u).succ.succ) ∧
       (∃ g ∈ G,g u.succ.succ=(z u).succ.succ):=by
     intro u;have bz:u.succ.succ≠ p0:=Fin.succ_ne_zero _;have c0:u.succ.succ≠ p1:=fun h=>Fin.succ_ne_zero u (Fin.succ_injective _ h)
     refine ⟨⟨y',bj,by simp only [y',y0,mul_apply,swap_apply_of_ne_of_ne bz c0,_p]⟩,?_⟩
     by_cases b2:u=a
     · subst b2;refine ⟨z'*y'*z',G.mul_mem (G.mul_mem b4 bj) b4,?_⟩;simp only [mul_apply,an];change z' (y' (z' a'))=b';rw [a9,al,b7]
     · by_cases b3:u=b
       · subst b3
         have b9:y' p1=p0:=by simp only [y',y0,mul_apply,swap_apply_right,p0,_x]
         refine ⟨z'*y'*z',G.mul_mem (G.mul_mem b4 bj) b4,?_⟩;simp only [mul_apply,bi];change z' (y' (z' b'))=a';rw [b8,b9,t]
       · have r:u.succ.succ≠ b':=fun h=>b3 (Fin.succ_injective _ (Fin.succ_injective _ h))
         have ar:(z u).succ.succ≠ b':=fun h =>
          b2 (z.injective ((Fin.succ_injective _ (Fin.succ_injective _ h)).trans an.symm))
         have af:(z u).succ.succ≠ p0:=Fin.succ_ne_zero _;refine ⟨z',b4,?_⟩
         simp only [z',z0,p0,p1,b',mul_apply,swap_apply_of_ne_of_ne r c0, swap_apply_of_ne_of_ne r bz,_p,swap_apply_of_ne_of_ne ar af]
   have ba:∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ u:Fin d,∃ g ∈ G,g u.succ.succ=(g0 u).succ.succ:=by
     intro g0 bw
     induction bw using closure_induction with
     | mem s hs =>
       intro u;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with rfl|rfl
       · exact (am u).1
       · exact (am u).2
     | one=>intro u;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro u;rcases ih2 u with ⟨g2,c4,h2⟩;rcases ih1 (f2 u) with ⟨g1,c5,h1⟩
       exact ⟨g1*g2,G.mul_mem c5 c4,by rw [mul_apply,h2,h1,mul_apply]⟩
     | inv f _ ih =>
       intro u;rcases ih (f⁻¹ u) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩;rw [_E] at h;exact (Perm.inv_eq_iff_eq).mpr h.symm
   have a4:∀ v:Fin (d+2),∃ g ∈ G,g p0=v:=by
     intro v
     refine Fin.cases ⟨1,G.one_mem,rfl⟩ (fun v1=>Fin.cases ⟨y',bj,al⟩ (fun u => ?_) v1) v
     rcases as a u with ⟨g0,bw,c6⟩;rcases ba g0 bw a with ⟨g,hg,c7⟩
     exact ⟨g*z',G.mul_mem hg b4,by rw [mul_apply,t,c7,c6]⟩
   intro i j;rcases a4 i with ⟨gi,c8,hi⟩;rcases a4 j with ⟨gj,c9,hj⟩
   exact ⟨gj*gi⁻¹,G.mul_mem c9 (G.inv_mem c8),by rw [mul_apply,← hi,_T,hj]⟩
 have bb:¬ y0.SameCycle p0 p1:=fun h=>_b (_f y) 0 h.symm;have bc:oL y0 p0=1:=_C (_f y)
 have bd:oL y0 p1=1:=by rw [show oL y0 p1=oL (_f y) 0 from _m (_f y) 0,_C]
 have bo:fullCycleType y'=2::ₘfullCycleType y:=by
   have h:=_v y0 bb;rw [bc,bd,_G,_G] at h;have m:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [m] at h
   have h1:fullCycleType y'+({1}+{1})=(2::ₘfullCycleType y)+({1}+{1}):=by rw [h];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have au:oL y' p0=2:=by rw [_N y0 bb,bc,bd]
 have a0:∀ u:Fin d,oL y' u.succ.succ=oL y u:=by
   intro u;have h1:¬ y0.SameCycle p0 u.succ.succ:=fun h=>_b (_f y) u.succ h.symm
   have h2:¬ y0.SameCycle p1 u.succ.succ:=fun h =>
     _b y u ((_g (_f y) 0 u.succ).mp h).symm
   rw [_U y0 h1 h2,_m,_m]
 set z1:=swap b' p0*z0*swap b' p0
 have a1:z1 b'=b':=by simp [z1,z0,p0,b',_x]
 have aa:z1 p1=p1:=by
   simp only [z1,z0,mul_apply,swap_apply_of_ne_of_ne p.symm l.symm]
   have q:_f (_f z) p1=p1:=by simp only [p1,_p,_x]
   rw [q,swap_apply_of_ne_of_ne p.symm l.symm]
 have bp:¬ z1.SameCycle b' p1:=by intro aj;have:=_au a1;have n:p1 ∈ _w z1 b':=_k.mpr aj;rw [this,Finset.mem_singleton] at n;exact p n.symm
 have ag:oL z1 b'=1:=(_s z1 b').mpr a1;have ah:oL z1 p1=1:=(_s z1 p1).mpr aa
 have bq:fullCycleType z1=fullCycleType z+{1}+{1}:=by
   have a6:swap b' p0=(swap b' p0)⁻¹ := by simp
   rw [show z1=swap b' p0*z0*(swap b' p0)⁻¹ by rw [← a6],_aV,
     _G,_G]
 have br:fullCycleType z'=2::ₘfullCycleType z:=by
   have h:=_v z1 bp;rw [ag,ah,bq] at h;have m:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [m] at h
   have h1:fullCycleType z'+({1}+{1})=(2::ₘfullCycleType z)+({1}+{1}):=by rw [h];simp only [← singleton_add];abel
   exact add_right_cancel h1
 have t:z' p0=a':=by simp only [z',z0,p0,p1,a',b',mul_apply, swap_apply_of_ne_of_ne a7.symm l,swap_apply_right,_p,bi,swap_apply_of_ne_of_ne e o]
 have a9:z' a'=p0:=by simp only [z',z0,p0,p1,a',b',mul_apply, swap_apply_of_ne_of_ne e ad,swap_apply_of_ne_of_ne e o, _p,an,swap_apply_left]
 have av:oL z' p0=2:=_ap (by rw [t];exact o) (by rw [t,a9])
 have a2:∀ u:Fin d,u≠ a→ u≠ b→ oL z' u.succ.succ=oL z u:=by
   intro u b2 b3;have r:u.succ.succ≠ b':=fun h=>b3 (Fin.succ_injective _ (Fin.succ_injective _ h));have ae:u.succ.succ≠ p1:=fun h=>Fin.succ_ne_zero u (Fin.succ_injective _ h)
   have h1:¬ z1.SameCycle b' u.succ.succ:=by intro aj;have n:u.succ.succ ∈ _w z1 b':=_k.mpr aj;rw [_au a1,Finset.mem_singleton] at n;exact r n
   have h2:¬ z1.SameCycle p1 u.succ.succ:=by intro aj;have n:u.succ.succ ∈ _w z1 p1:=_k.mpr aj;rw [_au aa,Finset.mem_singleton] at n;exact ae n
   rw [_U z1 h1 h2];have aq:u.succ.succ≠ p0:=Fin.succ_ne_zero _;have be:swap b' p0 u.succ.succ=u.succ.succ:=swap_apply_of_ne_of_ne r aq
   have a6:swap b' p0=(swap b' p0)⁻¹ := by simp
   have bf:(_w z1 u.succ.succ).card=(_w z0 u.succ.succ).card:=by
     refine card_bij (fun w _=>swap b' p0 w) ?_ (fun _ _ _ _ h=>(swap b' p0).injective h) ?_
     · intro w hw;rcases _k.mp hw with ⟨k,hk⟩;rw [_k];refine ⟨k,?_⟩
       rw [show z1=swap b' p0*z0*(swap b' p0)⁻¹ by rw [← a6],conj_zpow,
         mul_apply,mul_apply,← a6,be] at hk
       have:=congrArg (swap b' p0) hk;simpa using this
     · intro w hw;rcases _k.mp hw with ⟨k,hk⟩
       refine ⟨swap b' p0 w,_k.mpr ⟨k,?_⟩,by simp⟩
       rw [show z1=swap b' p0*z0*(swap b' p0)⁻¹ by rw [← a6],conj_zpow,
         mul_apply,mul_apply,← a6,be,hk]
   change (_w z1 u.succ.succ).card=oL z u
   rw [bf,show (_w z0 u.succ.succ).card=oL z0 u.succ.succ from rfl, _m,_m]
 set x1:=swap a' p1*x0
 have aw:¬ x0.SameCycle a' p1:=fun h =>
   _b x a ((_g (_f x) a.succ 0).mp h)
 have ab:oL x0 a'=oL x a:=by rw [_m,_m]
 have ax:oL x0 b'=oL x b:=by rw [_m,_m]
 have a5:oL x0 p1=1:=by rw [_m,_C]
 have bg:fullCycleType x1+{oL x a}=fullCycleType x+{oL x a+1}+{1}:=by
   have h:=_R x0 aw;rw [ab,a5,_G,_G] at h;have m:({oL x a,1}:Multiset ℕ)={oL x a}+{1}:=rfl;rw [m] at h
   have h1:(fullCycleType x1+{oL x a})+{1}=(fullCycleType x+{oL x a+1}+{1})+{1}:=by rw [add_assoc,h];abel
   exact add_right_cancel h1
 have ac:x1 p0=p0:=by simp only [x1,x0,mul_apply];have bh:_f (_f x) p0=p0:=_x _;rw [bh,swap_apply_of_ne_of_ne o.symm l]
 have bs:¬ x1.SameCycle b' p0:=by intro aj;have n:b' ∈ _w x1 p0:=_k.mpr aj.symm;rw [_au ac,Finset.mem_singleton] at n;exact a7 n
 have ai:oL x1 p0=1:=(_s x1 p0).mpr ac;have ay:x'=swap b' p0*x1:=mul_assoc _ _ _;have c:=_R x1 bs;rw [← ay,ai] at c;refine ⟨ak,bn,bo,br,au,av,a0,a2,?_,?_⟩
 · intro aj
   have bt:x0.SameCycle a' b' :=
     (_g (_f x) a.succ b.succ).mpr ((_g x a b).mpr aj)
   have bu:x1.SameCycle a' b':=(_j x0 aw b').mpr (Or.inl bt)
   have a3:oL x1 b'=oL x a+1:=by rw [← _a bu,_ah x0 aw,ab,a5]
   rw [a3] at c;have m:({oL x a+1,1}:Multiset ℕ)={oL x a+1}+{1}:=rfl;rw [m] at c
   have h1:(fullCycleType x'+{oL x a})+({oL x a+1}+{1}) =
       (fullCycleType x+{oL x a+2})+({oL x a+1}+{1}):=by
     calc (fullCycleType x'+{oL x a})+({oL x a+1}+{1})
         = (fullCycleType x'+({oL x a+1}+{1}))+{oL x a}:=by abel
       _=(fullCycleType x1+{oL x a})+{oL x a+1+1}:=by rw [c];abel
       _=(fullCycleType x+{oL x a+2})+({oL x a+1}+{1}):=by rw [bg,show oL x a+1+1=oL x a+2 by omega];abel
   exact add_right_cancel h1
 · intro bx
   have c3:¬ x0.SameCycle a' b':=fun h =>
     bx ((_g x a b).mp ((_g (_f x) a.succ b.succ).mp h))
   have bv:¬ x0.SameCycle p1 b':=fun h =>
     _b x b ((_g (_f x) 0 b.succ).mp h).symm
   have a3:oL x1 b'=oL x b:=by rw [_a1 x0 c3 bv,ax]
   rw [a3] at c;have az:({oL x b,1}:Multiset ℕ)={oL x b}+{1}:=rfl;have b0:({oL x a,oL x b}:Multiset ℕ)={oL x a}+{oL x b}:=rfl;have b1:({oL x a+1,oL x b+1}:Multiset ℕ)={oL x a+1}+{oL x b+1}:=rfl;rw [az] at c;rw [b0,b1]
   have h1:(fullCycleType x'+({oL x a}+{oL x b}))+{1} =
       (fullCycleType x+({oL x a+1}+{oL x b+1}))+{1}:=by
     calc (fullCycleType x'+({oL x a}+{oL x b}))+{1}
         = (fullCycleType x'+({oL x b}+{1}))+{oL x a}:=by abel
       _=(fullCycleType x1+{oL x a})+{oL x b+1}:=by rw [c];abel
       _=(fullCycleType x+({oL x a+1}+{oL x b+1}))+{1}:=by rw [bg];abel
   exact add_right_cancel h1
private lemma _al {d:ℕ} {b cr:Multiset ℕ} (hr:_aL d d b (2::ₘcr)):_J (d+2) (d+2) (2::ₘb) (2::ₘ2::ₘcr) 2 2:=by
 rcases hr with ⟨x,y,z,q,t,u,w,r⟩
 have c:fullCycleType x={d}:=by simpa using u
 rcases _d (r ▸ mem_cons_self 2 cr) with ⟨a,ha⟩;set b0:=z a
 have m:a≠ b0:=by intro heq;have:=(_s z a).mpr heq.symm;omega
 have s:z b0=a:=by
  have n:({a,b0}:Finset (Fin d)) ⊆ _w z a:=by
    intro v hv;simp only [mem_insert,Finset.mem_singleton] at hv;rcases hv with hv|hv
    · rw [hv];exact _b0 z a
    · rw [hv];exact _k.mpr ⟨1,by simp [b0]⟩
  have heq:({a,b0}:Finset (Fin d))=_w z a :=
    Finset.eq_of_subset_of_card_le n (by rw [Finset.card_pair m];exact le_of_eq ha)
  have e:z b0 ∈ ({a,b0}:Finset (Fin d)):=by rw [heq];exact _k.mpr ⟨2,by simp [b0,pow_two]⟩
  simp only [mem_insert,Finset.mem_singleton] at e;rcases e with h|h
  · exact h
  · exact absurd (z.injective h) m.symm
 rcases _cc q t m rfl s with
  ⟨hxyz',htr',hfy',hfz',k,l,_,_,f,_⟩
 have i:x.SameCycle a b0:=by
  have o:oL x a=d:=_A c a
  have j:_w x a=Finset.univ:=Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];exact o)
  exact _k.mp (j ▸ mem_univ b0)
 have g:=f i;rw [_A c a,c] at g
 have p:fullCycleType (swap b0.succ.succ 0*swap a.succ.succ (0:Fin (d+1)).succ*_f (_f x)) =
    (d+2)::ₘMultiset.replicate (d+2 - (d+2)) 1:=by
  have h1:fullCycleType (swap b0.succ.succ 0*swap a.succ.succ (0:Fin (d+1)).succ*_f (_f x))+{d} =
      ({d+2}:Multiset ℕ)+{d}:=by rw [g,add_comm]
  have h2:=add_right_cancel h1;simpa using h2
 exact ⟨_,_,_,0,hxyz',htr',p,by rw [hfy',w],by rw [hfz',r],k,l⟩
private lemma _aY {d w v:ℕ} {br cr:Multiset ℕ} (hr:_J d d (w::ₘbr) (v::ₘ2::ₘcr) w v):_J (d+2) (d+2) (w::ₘ2::ₘbr) (v::ₘ2::ₘ2::ₘcr) w v:=by
 rcases hr with ⟨x,y,z,u,r,a3,a4,a5,t,a6,a0⟩
 have b:fullCycleType x={d}:=by simpa using a4
 rcases _t z u (by rw [a0,t]) with ⟨a,g,ha⟩
 set b0:=z a
 have m:a≠ b0:=fun heq=>by have:=(_s z a).mpr heq.symm;omega
 have s:z b0=a:=by
   have n:({a,b0}:Finset (Fin d)) ⊆ _w z a:=by
     intro q hq;simp only [mem_insert,Finset.mem_singleton] at hq;rcases hq with hq|hq
     · rw [hq];exact _b0 z a
     · rw [hq];exact _k.mpr ⟨1,by simp [b0]⟩
   have heq:({a,b0}:Finset (Fin d))=_w z a :=
     Finset.eq_of_subset_of_card_le n (by rw [Finset.card_pair m];exact le_of_eq ha)
   have c:z b0 ∈ ({a,b0}:Finset (Fin d)):=by rw [heq];exact _k.mpr ⟨2,by simp [b0,pow_two]⟩
   simp only [mem_insert,Finset.mem_singleton] at c;rcases c with h|h
   · exact h
   · exact absurd (z.injective h) m.symm
 have a1:u≠ a:=fun h=>g (h ▸ SameCycle.refl z u)
 have a2:u≠ b0:=fun h=>g (h ▸ ⟨1,by simpa using s⟩)
 rcases _cc r a3 m rfl s with
   ⟨hxyz',htr',hfy',hfz',_,_,i,j,e,_⟩
 have k:x.SameCycle a b0:=by
   have o:oL x a=d:=_A b a
   have l:_w x a=Finset.univ:=Finset.eq_univ_of_card _ (by rw [Fintype.card_fin];exact o)
   exact _k.mp (l ▸ mem_univ b0)
 have f:=e k;rw [_A b a,b] at f
 have p:fullCycleType (swap b0.succ.succ 0*swap a.succ.succ (0:Fin (d+1)).succ*_f (_f x)) =
     (d+2)::ₘMultiset.replicate (d+2 - (d+2)) 1:=by
   have h1:fullCycleType (swap b0.succ.succ 0*swap a.succ.succ (0:Fin (d+1)).succ*_f (_f x))+{d} =
       ({d+2}:Multiset ℕ)+{d}:=by rw [f,add_comm]
   simpa using add_right_cancel h1
 refine ⟨_,_,_,u.succ.succ,hxyz',htr',p,?_,?_,(i u).trans a6,(j u a1 a2).trans a0⟩
 · rw [hfy',a5,cons_swap]
 · rw [hfz',t,cons_swap]
private lemma _a6 {d f w v:ℕ} {b_rem c_rem:Multiset ℕ} (bp:1≤ f) (hfd:f≤ d) (hr:_aL d f (w::ₘb_rem) (v::ₘc_rem)):_J (d+2) (f+2) ((w+2)::ₘb_rem) ((v+2)::ₘc_rem) (w+2) (v+2):=by
 rcases hr with ⟨x,y,z,b4,bm,bg,br,bs⟩;rcases _d (bg ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _d (br ▸ mem_cons_self w b_rem) with ⟨bn,be⟩;rcases _d (bs ▸ mem_cons_self v c_rem) with ⟨bo,bf⟩;rcases _af b4 bm bp bg hg bn with ⟨k,aw,aa⟩;rcases _ag b4 bm bp bg hg bo with ⟨a,ax,ay⟩;have u:oL y k=w:=(_a aw).symm.trans be;have ao:oL z a=v:=(_a ax).symm.trans bf;have a0:oL x (y k)=f:=(_a aa).symm.trans hg
 rcases _bB b4 bm k with
  ⟨az,b5,aq,ar,b6,ak,al,_,_,_,t⟩
 set bh:=swap k.succ (0:Fin (d+1));set ba:=swap (y k).succ (0:Fin (d+1));set ab:=_f x*ba;set a3:=_f y*bh;set av:=_f z
 have ac:fullCycleType ab=(f+1)::ₘMultiset.replicate (d - f) 1:=by
  rw [a0,bg] at aq
  exact add_right_cancel (by rw [aq];simp only [← singleton_add];abel)
 have ad:fullCycleType a3=(w+1)::ₘb_rem:=by
  rw [u,br] at ar
  exact add_right_cancel (by rw [ar];simp only [← singleton_add];abel)
 have ae:fullCycleType av=1::ₘv::ₘc_rem:=by rw [b6,bs,_D]
 have a4:¬ (_f x).SameCycle (y k).succ 0:=_b x (y k)
 have m:oL ab (a3 a.succ)=f+1:=by
  have b2:oL ab (y k).succ=f+1:=by rw [_N (_f x) a4,_m,_C,a0]
  by_cases bq:a=k
  · subst bq
    have p:a3 a.succ=0:=by show _f y (swap a.succ 0 a.succ)=0;rw [swap_apply_left,_x]
    rw [p]
    have bi:ab.SameCycle (y a).succ 0 :=
     (_l (_f x) a4 0).mpr (Or.inr (SameCycle.refl _ 0))
    rw [← _a bi,b2]
  · have bt:a.succ≠ k.succ:=fun h=>bq (Fin.succ_injective _ h)
    have p:a3 a.succ=(y a).succ:=by
     show _f y (swap k.succ 0 a.succ)=(y a).succ
     rw [swap_apply_of_ne_of_ne bt (Fin.succ_ne_zero a),_p]
    rw [p]
    have bb:(_f x).SameCycle (y k).succ (y a).succ :=
     (_g x (y k) (y a)).mpr (aa.symm.trans ay)
    have bj:ab.SameCycle (y k).succ (y a).succ :=
     (_l (_f x) a4 (y a).succ).mpr (Or.inl bb)
    rw [← _a bj,b2]
 have c:oL av a.succ=v:=(t a).1.trans ao
 rcases _b7 az b5 a.succ with
  ⟨b0,b7,as,b8,au,o,am,an,a2,_,a7⟩
 set bk:=swap a.succ.succ (0:Fin (d+2));set bc:=swap (a3 a.succ).succ (0:Fin (d+2));set bd:=_f ab*bc;set a1:=_f a3;set q:=bk*_f av
 have af:fullCycleType bd=(f+2)::ₘMultiset.replicate (d+2 - (f+2)) 1:=by
  rw [m,ac] at as
  have bl:d+2 - (f+2)=d - f:=by omega
  rw [bl]
  exact add_right_cancel (by rw [as];simp only [← singleton_add];abel)
 have ag:fullCycleType a1=1::ₘ(w+1)::ₘb_rem:=by rw [b8,ad,_D]
 have ah:fullCycleType q=1::ₘ(v+1)::ₘc_rem:=by
  rw [c,ae] at au
  exact add_right_cancel (by rw [au];simp only [← singleton_add];abel)
 set n:Fin (d+2):=(0:Fin (d+1)).succ;set b:Fin (d+2):=0;have a5:¬ a1.SameCycle n b:=_b a3 0;have b3:¬ av.SameCycle a.succ 0:=_b z a;have l:=a2 (0:Fin (d+1)) b3;have a6:¬ q.SameCycle n b:=fun hsc=>l.2 (an.trans hsc.symm)
 have e:oL a1 n=w+1:=by rw [(a7 0).1,ak,u]
 have i:oL q n=1:=by rw [l.1,al]
 have j:oL q b=v+1:=by rw [am,c]
 rcases _b9 b0 b7 a5 a6 with ⟨b1,b9,a8,a9⟩
 have ai:fullCycleType (a1*swap n b)=(w+2)::ₘb_rem:=by
  rw [e,o,ag] at a8;have ap:({w+1,1}:Multiset ℕ)={w+1}+{1}:=rfl;rw [ap] at a8
  exact add_right_cancel (by rw [a8];simp only [← singleton_add];abel)
 have aj:fullCycleType (swap n b*q)=(v+2)::ₘc_rem:=by
  rw [i,j,ah] at a9;have ap:({1,v+1}:Multiset ℕ)={1}+{v+1}:=rfl;rw [ap] at a9
  exact add_right_cancel (by rw [a9,show 1+(v+1)=v+2 by omega];simp only [← singleton_add];abel)
 have r:oL (a1*swap n b) b=w+2:=by have hsc:=(_l a1 a5 b).mpr (Or.inr (SameCycle.refl _ b));rw [← _a hsc,_N a1 a5,e,o]
 have s:oL (swap n b*q) b=v+2:=by have hsc:=(_j q a6 b).mpr (Or.inr (SameCycle.refl _ b));rw [← _a hsc,_ah q a6,i,j];omega
 exact ⟨bd,a1*swap n b,swap n b*q,b,b1,b9,af,ai,aj, r,s⟩
private lemma _aF (t:ℕ):∀ {d f w v:ℕ} {br cr:Multiset ℕ},f≤ d→ _J d f (w::ₘbr) (v::ₘcr) w v→ _J (d+t) f ((w+t)::ₘbr) ((v+t)::ₘcr) (w+t) (v+t):=by
 induction t with
 | zero=>intro d f w v br cr _ hr;simpa using hr
 | succ t ih =>
  intro d f w v br cr l hr;rcases ih l hr with ⟨x,y,z,u,i,m,n,o,p,j,k⟩;rcases _bd i m u with ⟨hxyz',htr',hfx',hfy',hfz',_,a,_,b⟩
  have c:fullCycleType (swap u.succ 0*_f x*swap u.succ 0) =
    f::ₘMultiset.replicate (d+t+1 - f) 1:=by
   rw [hfx',n,cons_add]
   have h:Multiset.replicate (d+t - f) 1+{1}=Multiset.replicate (d+t+1 - f) 1:=by rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
   rw [h]
  have e:fullCycleType (swap u.succ 0*_f y)=(w+t+1)::ₘbr:=by
   rw [j,o] at hfy'
   exact add_right_cancel (by rw [hfy'];simp only [← singleton_add];abel)
  have g:fullCycleType (_f z*swap u.succ 0)=(v+t+1)::ₘcr:=by
   rw [k,p] at hfz'
   exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
  exact _u (by omega) rfl ⟨_,_,_,u.succ,hxyz',htr',c,e,g,
   by rw [(a u (SameCycle.refl _ _)).1,j];omega,
   by rw [(b u (SameCycle.refl _ _)).1,k];omega⟩
private lemma _ai (t:ℕ) {d f w v w' v':ℕ} {br cr:Multiset ℕ} (ck:1≤ f) (hfd:f≤ d) (hr:_J d f (w::ₘw'::ₘbr) (v::ₘv'::ₘcr) w v):_J (d+2+t) (f+2) (w::ₘ(w'+2+t)::ₘbr) (v::ₘ(v'+2+t)::ₘcr) w v:=by
 have bs:∃ (x y z:Perm (Fin (d+2))) (u e:Fin (d+2)),
   x*y*z=1∧Transitive x y z ∧
   fullCycleType x=(f+2)::ₘMultiset.replicate (d+2 - (f+2)) 1 ∧
   fullCycleType y=w::ₘ(w'+2)::ₘbr ∧
   fullCycleType z=v::ₘ(v'+2)::ₘcr ∧
   oL y u=w∧oL z u=v∧oL y e=w'+2∧oL z e=v'+2 ∧
   ¬ y.SameCycle e u∧¬ z.SameCycle e u:=by
  rcases hr with ⟨x,y,z,u,an,bx,bq,c4,c5,c6,c7⟩;rcases _d (bq ▸ mem_cons_self f _) with ⟨g,hg⟩
  rcases _t y u (by rw [c6,c4]) with ⟨ci,cb,cc⟩
  rcases _t z u (by rw [c7,c5]) with ⟨cj,cd,ce⟩
  rcases _af an bx ck bq hg ci with ⟨m,ar,as⟩;rcases _ag an bx ck bq hg cj with ⟨b,au,bi⟩;have ad:oL y m=w':=(_a ar).symm.trans cc;have ba:oL z b=v':=(_a au).symm.trans ce;have ae:oL x (y m)=f:=(_a as).symm.trans hg;have aq:¬ y.SameCycle m u:=fun h=>cb (ar.trans h).symm;have bh:¬ z.SameCycle b u:=fun h=>cd (au.trans h).symm
  rcases _bB an bx m with
   ⟨bj,bz,bd,be,c0,b7,b8,bk,a8,_,c⟩
  set av:=_f x*swap (y m).succ (0:Fin (d+1));set ab:=_f y*swap m.succ (0:Fin (d+1));set aw:=_f z
  have ax:fullCycleType av=(f+1)::ₘMultiset.replicate (d - f) 1:=by
   rw [ae,bq] at bd
   exact add_right_cancel (by rw [bd];simp only [← singleton_add];abel)
  have ay:fullCycleType ab=w::ₘ(w'+1)::ₘbr:=by
   rw [ad,c4] at be
   exact add_right_cancel (by rw [be];simp only [← singleton_add];abel)
  have az:fullCycleType aw=1::ₘv::ₘv'::ₘcr:=by rw [c0,c5,_D]
  have ai:¬ (_f x).SameCycle (y m).succ 0:=_b x (y m)
  have a7:oL av (ab b.succ)=f+1:=by
   have bp:oL av (y m).succ=f+1:=by rw [_N (_f x) ai,_m,_C,ae]
   by_cases cl:b=m
   · subst cl
     have ac:ab b.succ=0:=by show _f y (swap b.succ 0 b.succ)=0;rw [swap_apply_left,_x]
     rw [ac]
     have cf:av.SameCycle (y b).succ 0 :=
      (_l (_f x) ai 0).mpr (Or.inr (SameCycle.refl _ 0))
     rw [← _a cf,bp]
   · have cq:b.succ≠ m.succ:=fun h=>cl (Fin.succ_injective _ h)
     have ac:ab b.succ=(y b).succ:=by
      show _f y (swap m.succ 0 b.succ)=(y b).succ
      rw [swap_apply_of_ne_of_ne cq (Fin.succ_ne_zero b),_p]
     rw [ac]
     have c8:(_f x).SameCycle (y m).succ (y b).succ :=
      (_g x (y m) (y b)).mpr (as.symm.trans bi)
     have cg:av.SameCycle (y m).succ (y b).succ :=
      (_l (_f x) ai (y b).succ).mpr (Or.inl c8)
     rw [← _a cg,bp]
  have o:oL aw b.succ=v':=(c b).1.trans ba
  rcases _b7 bj bz b.succ with
   ⟨bl,c1,bf,c2,bg,a9,b9,aa,s,_,n⟩
  set c9:=_f av*swap (ab b.succ).succ (0:Fin (d+2));set l:=_f ab;set i:=swap b.succ.succ (0:Fin (d+2))*_f aw
  have b0:fullCycleType c9=(f+2)::ₘMultiset.replicate (d+2 - (f+2)) 1:=by
   rw [a7,ax] at bf
   rw [show d+2 - (f+2)=d - f by omega]
   exact add_right_cancel (by rw [bf];simp only [← singleton_add];abel)
  have b1:fullCycleType l=1::ₘw::ₘ(w'+1)::ₘbr:=by rw [c2,ay,_D]
  have b2:fullCycleType i=1::ₘv::ₘ(v'+1)::ₘcr:=by
   rw [o,az] at bg
   exact add_right_cancel (by rw [bg];simp only [← singleton_add];abel)
  set j:Fin (d+2):=(0:Fin (d+1)).succ;set a:Fin (d+2):=0;have a0:¬ l.SameCycle j a:=_b ab 0;have bt:¬ aw.SameCycle b.succ 0:=_b z b;have a1:=s (0:Fin (d+1)) bt;have a2:¬ i.SameCycle j a:=fun hsc=>a1.2 (aa.trans hsc.symm)
  have p:oL l j=w'+1:=by rw [(n 0).1,b7,ad]
  have q:oL i j=1:=by rw [a1.1,b8]
  have r:oL i a=v'+1:=by rw [b9,o]
  rcases _b9 bl c1 a0 a2 with ⟨bm,c3,ao,ap⟩
  have b3:fullCycleType (l*swap j a)=w::ₘ(w'+2)::ₘbr:=by
   rw [p,a9,b1] at ao;have bb:({w'+1,1}:Multiset ℕ)={w'+1}+{1}:=rfl;rw [bb] at ao
   exact add_right_cancel (by rw [ao];simp only [← singleton_add];abel)
  have b4:fullCycleType (swap j a*i)=v::ₘ(v'+2)::ₘcr:=by
   rw [q,r,b2] at ap;have bb:({1,v'+1}:Multiset ℕ)={1}+{v'+1}:=rfl;rw [bb] at ap
   exact add_right_cancel (by rw [ap,show 1+(v'+1)=v'+2 by omega];simp only [← singleton_add];abel)
  have a3:¬ l.SameCycle j u.succ.succ:=by intro hsc;have h1:ab.SameCycle 0 u.succ:=((n 0).2 u.succ).mp hsc;exact (a8 u aq).2 (bk.trans h1)
  have a4:¬ l.SameCycle a u.succ.succ:=fun h=>_b ab u.succ h.symm;have bc:¬ aw.SameCycle b.succ u.succ:=fun h=>bh ((c b).2 u |>.mp h);have af:=s u.succ bc
  have a5:¬ i.SameCycle j u.succ.succ:=by intro hsc;have h1:=(_K aw b.succ 0 u.succ).mp hsc;exact _b z u h1.symm
  have a6:¬ i.SameCycle a u.succ.succ:=fun h=>af.2 (aa.trans h)
  have b5:oL (l*swap j a) u.succ.succ=w:=by rw [_U l a3 a4,(n u.succ).1,(a8 u aq).1,c6]
  have b6:oL (swap j a*i) u.succ.succ=v:=by rw [_a1 i a5 a6,af.1,(c u).1,c7]
  have aj:oL (l*swap j a) a=w'+2:=by have hsc:=(_l l a0 a).mpr (Or.inr (SameCycle.refl _ a));rw [← _a hsc,_N l a0,p,a9]
  have ak:oL (swap j a*i) a=v'+2:=by have hsc:=(_j i a2 a).mpr (Or.inr (SameCycle.refl _ a));rw [← _a hsc,_ah i a2,q,r];omega
  have al:¬ (l*swap j a).SameCycle a u.succ.succ:=by
   intro hsc;have h1:=(_l l a0 a).mpr (Or.inr (SameCycle.refl _ a));rcases (_l l a0 u.succ.succ).mp (h1.trans hsc) with ha|hb
   · exact a3 ha
   · exact a4 hb
  have am:¬ (swap j a*i).SameCycle a u.succ.succ:=by
   intro hsc;have h1:=(_j i a2 a).mpr (Or.inr (SameCycle.refl _ a));rcases (_j i a2 u.succ.succ).mp (h1.trans hsc) with ha|hb
   · exact a5 ha
   · exact a6 hb
  exact ⟨c9,l*swap j a,swap j a*i,u.succ.succ,a,bm,c3,b0,b3,b4, b5,b6,aj,ak,al,am⟩
 have ca:∀ k:ℕ,∃ (x y z:Perm (Fin (d+2+k))) (u e:Fin (d+2+k)),
   x*y*z=1∧Transitive x y z ∧
   fullCycleType x=(f+2)::ₘMultiset.replicate (d+2+k - (f+2)) 1 ∧
   fullCycleType y=w::ₘ(w'+2+k)::ₘbr ∧
   fullCycleType z=v::ₘ(v'+2+k)::ₘcr ∧
   oL y u=w∧oL z u=v∧oL y e=w'+2+k∧oL z e=v'+2+k ∧
   ¬ y.SameCycle e u∧¬ z.SameCycle e u:=by
  intro k
  induction k with
  | zero=>simpa using bs
  | succ k ih =>
   rcases ih with ⟨x,y,z,u,e,an,bx,bq,c4,c5,c6,c7,cm,cn,co,cp⟩
   rcases _bd an bx e with
     ⟨hxyz',htr',hfx',hfy',hfz',ag,bn,ah,bo⟩
   have bu:fullCycleType (swap e.succ 0*_f x*swap e.succ 0) =
      (f+2)::ₘMultiset.replicate (d+2+k+1 - (f+2)) 1:=by
     rw [hfx',bq,cons_add]
     have ch:Multiset.replicate (d+2+k - (f+2)) 1+{1} =
       Multiset.replicate (d+2+k+1 - (f+2)) 1:=by
      rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
     rw [ch]
   have bv:fullCycleType (swap e.succ 0*_f y)=w::ₘ(w'+2+(k+1))::ₘbr:=by
     rw [cm,c4] at hfy'
     exact add_right_cancel (by rw [hfy',show w'+2+(k+1)=w'+2+k+1 by omega];simp only [← singleton_add];abel)
   have bw:fullCycleType (_f z*swap e.succ 0)=v::ₘ(v'+2+(k+1))::ₘcr:=by
     rw [cn,c5] at hfz'
     exact add_right_cancel (by rw [hfz',show v'+2+(k+1)=v'+2+k+1 by omega];simp only [← singleton_add];abel)
   refine ⟨_,_,_,u.succ,e.succ,hxyz',htr',bu,bv,bw,
     (ag u co).1.trans c6,(ah u cp).1.trans c7,
     by rw [(bn e (SameCycle.refl _ _)).1,cm];omega,
     by rw [(bo e (SameCycle.refl _ _)).1,cn];omega,
     (ag u co).2,(ah u cp).2⟩
 rcases ca t with ⟨x,y,z,u,_,an,bx,bq,c4,c5,c6,c7,_,_,_,_⟩;exact ⟨x,y,z,u,an,bx,bq,c4,c5,c6,c7⟩
private lemma _ac {d d₂ f w w₂:ℕ} {b_rem c b₂_rem c₂:Multiset ℕ} (a8:1≤ f) (hfd:f≤ d) (hr:_aL d f (w::ₘb_rem) c) {x₂ y₂ z₂:Perm (Fin d₂)} (u₂:Fin d₂) (b:x₂*y₂*z₂=1) (n:Transitive x₂ y₂ z₂) (e:fullCycleType x₂={d₂}) (o:fullCycleType y₂=w₂::ₘb₂_rem) (p:fullCycleType z₂=c₂) (q:oL y₂ u₂=w₂):_aL (d+d₂) (f+d₂) ((w+w₂)::ₘ(b_rem+b₂_rem)) (c+c₂):=by
 rcases hr with ⟨x,y,z,a0,a6,a4,a7,ab⟩;rcases _d (a4 ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _d (a7 ▸ mem_cons_self w b_rem) with ⟨a5,a1⟩;rcases _af a0 a6 a8 a4 hg a5 with ⟨a,l,m⟩;have i:oL y a=w:=(_a l).symm.trans a1;have j:oL x (y a)=f:=(_a m).symm.trans hg;have r:oL x₂ (y₂ u₂)=d₂:=_A e (y₂ u₂);set s:=finSumFinEquiv (Sum.inl a);set t:=finSumFinEquiv (Sum.inr u₂);set u:=finSumFinEquiv (Sum.inl (y a));set v:=finSumFinEquiv (Sum.inr (y₂ u₂));have a9:¬ (_i x x₂).SameCycle u v:=_q x x₂ (y a) (y₂ u₂);have aa:¬ (_i y y₂).SameCycle s t:=_q y y₂ a u₂
 have a2:fullCycleType (_i x x₂*swap u v) =
   (f+d₂)::ₘMultiset.replicate (d+d₂ - (f+d₂)) 1:=by
  have h:=_v (_i x x₂) a9;rw [_Q,_a7,_ad,j,r,a4,e] at h;have k:({f,d₂}:Multiset ℕ)={f}+{d₂}:=rfl
  rw [k] at h;rw [show d+d₂ - (f+d₂)=d - f by omega]
  exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 have a3:fullCycleType (_i y y₂*swap s t)=(w+w₂)::ₘ(b_rem+b₂_rem):=by
  have h:=_v (_i y y₂) aa;rw [_Q,_a7,_ad,i,q,a7,o] at h;have k:({w,w₂}:Multiset ℕ)={w}+{w₂}:=rfl;rw [k] at h
  exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 exact ⟨_i x x₂*swap u v,_i y y₂*swap s t,_i z z₂,
  _bx a0 b a u₂,_bl a0 b a6 n a u₂,
  a2,a3,by rw [_Q,ab,p]⟩
private lemma _aC {d d₂ f w v w' w₂:ℕ} {br c b₂_rem c₂:Multiset ℕ} (ae:1≤ f) (hfd:f≤ d) (hr:_J d f (w::ₘw'::ₘbr) c w v) {x₂ y₂ z₂:Perm (Fin d₂)} (u₂:Fin d₂) (b:x₂*y₂*z₂=1) (p:Transitive x₂ y₂ z₂) (i:fullCycleType x₂={d₂}) (q:fullCycleType y₂=w₂::ₘb₂_rem) (r:fullCycleType z₂=c₂) (s:oL y₂ u₂=w₂):_J (d+d₂) (f+d₂) (w::ₘ(w'+w₂)::ₘ(br+b₂_rem)) (c+c₂) w v:=by
 rcases hr with ⟨x,y,z,u,a4,ab,a9,ac,ah,ad,ai⟩;rcases _d (a9 ▸ mem_cons_self f _) with ⟨g,hg⟩
 rcases _t y u (by rw [ad,ac]) with ⟨aa,a5,a6⟩
 rcases _af a4 ab ae a9 hg aa with ⟨a,e,o⟩;have j:oL y a=w':=(_a e).symm.trans a6;have k:oL x (y a)=f:=(_a o).symm.trans hg;have t:oL x₂ (y₂ u₂)=d₂:=_A i (y₂ u₂);set m:=finSumFinEquiv (Sum.inl a);set n:=finSumFinEquiv (Sum.inr u₂);set a0:=finSumFinEquiv (Sum.inl (y a));set a1:=finSumFinEquiv (Sum.inr (y₂ u₂));set u':=finSumFinEquiv (Sum.inl u:Fin d ⊕ Fin d₂);have af:¬ (_i x x₂).SameCycle a0 a1:=_q x x₂ (y a) (y₂ u₂);have ag:¬ (_i y y₂).SameCycle m n:=_q y y₂ a u₂
 have a7:fullCycleType (_i x x₂*swap a0 a1) =
   (f+d₂)::ₘMultiset.replicate (d+d₂ - (f+d₂)) 1:=by
  have h:=_v (_i x x₂) af;rw [_Q,_a7,_ad,k,t,a9,i] at h;have l:({f,d₂}:Multiset ℕ)={f}+{d₂}:=rfl
  rw [l] at h;rw [show d+d₂ - (f+d₂)=d - f by omega]
  exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 have a8:fullCycleType (_i y y₂*swap m n)=w::ₘ(w'+w₂)::ₘ(br+b₂_rem):=by
  have h:=_v (_i y y₂) ag;rw [_Q,_a7,_ad,j,s,ac,q] at h;have l:({w',w₂}:Multiset ℕ)={w'}+{w₂}:=rfl;rw [l] at h
  exact add_right_cancel (by rw [h];simp only [← singleton_add];abel)
 have a2:¬ (_i y y₂).SameCycle m u':=fun h =>
  a5 (e.trans ((_aj y y₂ a u).mp h)).symm
 have a3:¬ (_i y y₂).SameCycle n u':=fun h =>
  _q y y₂ u u₂ h.symm
 exact ⟨_i x x₂*swap a0 a1,_i y y₂*swap m n,_i z z₂,u',
  _bx a4 b a u₂,_bl a4 b ab p a u₂,
  a7,a8,by rw [_Q,ah,r],
  by rw [_U (_i y y₂) a2 a3,_a7,ad],
  by rw [_a7,ai]⟩
private lemma _bg:∃ (x y z:Perm (Fin 4)) (u:Fin 4), x*y*z=1∧Transitive x y z∧fullCycleType x={4}∧fullCycleType y=4::ₘ0∧fullCycleType z={2,2}∧oL y u=4:=by
 let x:Perm (Fin 4):=_O [[0,1,2,3]];let y:Perm (Fin 4):=_O [[0,1,2,3]];let z:Perm (Fin 4):=_O [[0,2],[1,3]]
 have a:fullCycleType x={4}:=by
  have hc:=_H ([[0,1,2,3]]:List (List (Fin 4))) (by decide) (by decide) (by decide)
  simp only [fullCycleType,x,hc];decide
 refine ⟨x,y,z,0,Equiv.ext (fun v=>by fin_cases v <;> decide),
  _a8 (fun k=>by fin_cases k <;> decide),
  a,a,?_,_A a 0⟩
 have hc:=_H ([[0,2],[1,3]]:List (List (Fin 4))) (by decide) (by decide) (by decide)
 simp only [fullCycleType,z,hc];decide
private lemma _c1:∃ (x y z:Perm (Fin 6)) (u:Fin 6), x*y*z=1∧Transitive x y z∧fullCycleType x={6}∧fullCycleType y=2::ₘ{4}∧fullCycleType z={2,2,2}∧oL y u=2:=by
 let x:Perm (Fin 6):=_O [[0,1,2,3,4,5]];let y:Perm (Fin 6):=_O [[0,3],[1,2,4,5]];let z:Perm (Fin 6):=_O [[0,4],[1,3],[2,5]]
 refine ⟨x,y,z,0,Equiv.ext (fun v=>by fin_cases v <;> decide),
   _a8 (fun k=>by fin_cases k <;> decide),
   ?_,?_,?_,_ap (by decide) (by decide)⟩
 · have hc:=_H ([[0,1,2,3,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,x,hc];decide
 · have hc:=_H ([[0,3],[1,2,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,y,hc];decide
 · have hc:=_H ([[0,4],[1,3],[2,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,z,hc];decide
private lemma _c2:∃ (x y z:Perm (Fin 8)) (u:Fin 8), x*y*z=1∧Transitive x y z∧fullCycleType x={8}∧fullCycleType y=2::ₘ{3,3}∧fullCycleType z={2,2,2,2}∧oL y u=2:=by
 let x:Perm (Fin 8):=_O [[0,1,2,3,4,5,6,7]];let y:Perm (Fin 8):=_O [[0,3,5],[1,4,7],[2,6]];let z:Perm (Fin 8):=_O [[0,4],[1,5],[2,7],[3,6]]
 refine ⟨x,y,z,2,Equiv.ext (fun v=>by fin_cases v <;> decide),
   _a8 (fun k=>by fin_cases k <;> decide),
   ?_,?_,?_,_ap (by decide) (by decide)⟩
 · have hc:=_H ([[0,1,2,3,4,5,6,7]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,x,hc];decide
 · have hc:=_H ([[0,3,5],[1,4,7],[2,6]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,y,hc];decide
 · have hc:=_H ([[0,4],[1,5],[2,7],[3,6]]:List (List (Fin 8))) (by decide) (by decide) (by decide)
   simp only [fullCycleType,z,hc];decide
private lemma _cO:_J 5 5 {2,3} {3,2} 2 3:=by
 let x:Perm (Fin 5):=_O [[0,1,2,3,4]];let y:Perm (Fin 5):=_O [[0,2],[1,3,4]];let z:Perm (Fin 5):=_O [[0,3],[1,2,4]]
 have d:x*y*z=1:=Equiv.ext (fun v=>by fin_cases v <;> decide)
 have h:Transitive x y z:=_a8 (fun k=>by fin_cases k <;> decide)
 have i:fullCycleType x=5::ₘMultiset.replicate (5 - 5) 1:=by
  have hc:=_H ([[0,1,2,3,4]]:List (List (Fin 5))) (by decide) (by decide) (by decide)
  simp only [fullCycleType,x,hc];decide
 have j:fullCycleType y={2,3}:=by
  have hc:=_H ([[0,2],[1,3,4]]:List (List (Fin 5))) (by decide) (by decide) (by decide)
  simp only [fullCycleType,y,hc];decide
 have g:fullCycleType z={3,2}:=by
  have hc:=_H ([[0,3],[1,2,4]]:List (List (Fin 5))) (by decide) (by decide) (by decide)
  simp only [fullCycleType,z,hc];decide
 have l:oL y 2=2:=_ap (by decide) (by decide)
 have m:oL z 2=3:=by
  have e:oL z 2 ∈ ({3,2}:Multiset ℕ):=g ▸ _X z 2
  have hne2:oL z 2≠2:=by
   intro h2
   have f:({2,z 2}:Finset (Fin 5)) ⊆ _w z 2:=by
    intro v hv;simp only [mem_insert,Finset.mem_singleton] at hv;rcases hv with hv|hv
    · rw [hv];exact _b0 z 2
    · rw [hv];exact _k.mpr ⟨1,by simp⟩
   have n:(2:Fin 5)≠ z 2:=by decide
   have o:({2,z 2}:Finset (Fin 5))=_w z 2 :=
    Finset.eq_of_subset_of_card_le f (by rw [Finset.card_pair n];exact le_of_eq h2)
   have a:z (z 2) ∈ ({2,z 2}:Finset (Fin 5)):=by rw [o];exact _k.mpr ⟨2,by simp [pow_two]⟩
   have b:z (z 2)≠2:=by decide
   have c:z (z 2)≠ z 2:=by decide
   simp only [mem_insert,Finset.mem_singleton] at a;exact a.elim b c
  simp at e;omega
 exact ⟨x,y,z,2,d,h,i,j,g,l,m⟩
private lemma _ci:_J 6 6 {2,2,2} {3,3} 2 3:=by
 let x:Perm (Fin 6):=_O [[0,1,2,3,4,5]];let y:Perm (Fin 6):=_O [[0,3],[1,4],[2,5]];let z:Perm (Fin 6):=_O [[0,2,4],[1,3,5]]
 have a:x*y*z=1:=Equiv.ext (fun v=>by fin_cases v <;> decide)
 have d:Transitive x y z:=_a8 (fun k=>by fin_cases k <;> decide)
 have e:fullCycleType x=6::ₘMultiset.replicate (6 - 6) 1:=by
  have hc:=_H ([[0,1,2,3,4,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
  simp only [fullCycleType,x,hc];decide
 have f:fullCycleType y={2,2,2}:=by
  have hc:=_H ([[0,3],[1,4],[2,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
  simp only [fullCycleType,y,hc];decide
 have c:fullCycleType z={3,3}:=by
  have hc:=_H ([[0,2,4],[1,3,5]]:List (List (Fin 6))) (by decide) (by decide) (by decide)
  simp only [fullCycleType,z,hc];decide
 have g:oL y 0=2:=_ap (by decide) (by decide)
 have h:oL z 0=3:=by have b:oL z 0 ∈ ({3,3}:Multiset ℕ):=c ▸ _X z 0;simp at b;omega
 exact ⟨x,y,z,0,a,d,e,f,c,g,h⟩
private lemma _aS {d f v:ℕ} {b cr:Multiset ℕ} (s:1≤ f) (hfd:f≤ d) (hr:_aL d f b (v::ₘcr)):_J (d+1) (f+1) (1::ₘb) ((v+1)::ₘcr) 1 (v+1):=by
 rcases hr with ⟨x,y,z,k,q,o,t,r⟩;rcases _d (o ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _d (r ▸ mem_cons_self v cr) with ⟨p,l⟩;rcases _ag k q s o hg p with ⟨e,u,w⟩;have a:oL z e=v:=(_a u).symm.trans l;have j:oL x (y e)=f:=(_a w).symm.trans hg;rcases _b7 k q e with ⟨hxyz',htr',hfx',hfy',hfz',m,n,_,_,_,_⟩
 have c:fullCycleType (_f x*swap (y e).succ 0) =
   (f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
  rw [j,o] at hfx';rw [show d+1 - (f+1)=d - f by omega]
  exact add_right_cancel (by rw [hfx'];simp only [← singleton_add];abel)
 have h:fullCycleType (_f y)=1::ₘb:=by rw [hfy',t,_D]
 have i:fullCycleType (swap e.succ 0*_f z)=(v+1)::ₘcr:=by
  rw [a,r] at hfz'
  exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
 exact ⟨_,_,_,0,hxyz',htr',c,h,i,m,by rw [n,a]⟩
private lemma _ar {d f w v v':ℕ} {br cr:Multiset ℕ} (a2:1≤ f) (hfd:f≤ d) (hr:_J d f (w::ₘbr) (v::ₘv'::ₘcr) w v):_J (d+1) (f+1) (w::ₘ1::ₘbr) (v::ₘ(v'+1)::ₘcr) w v:=by
 rcases hr with ⟨x,y,z,u,n,s,q,a3,t,a4,a0⟩;rcases _d (q ▸ mem_cons_self f _) with ⟨g,hg⟩
 rcases _t z u (by rw [a0,t]) with ⟨r,o,p⟩
 rcases _ag n s a2 q hg r with ⟨e,a1,a5⟩;have l:oL z e=v':=(_a a1).symm.trans p;have m:oL x (y e)=f:=(_a a5).symm.trans hg;have c:¬ z.SameCycle e u:=fun h=>o (a1.trans h).symm;rcases _b7 n s e with ⟨hxyz',htr',hfx',hfy',hfz',_,_,_,a,_,b⟩
 have i:fullCycleType (_f x*swap (y e).succ 0) =
   (f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
  rw [m,q] at hfx';rw [show d+1 - (f+1)=d - f by omega]
  exact add_right_cancel (by rw [hfx'];simp only [← singleton_add];abel)
 have j:fullCycleType (_f y)=w::ₘ1::ₘbr:=by rw [hfy',a3,_D,cons_swap]
 have k:fullCycleType (swap e.succ 0*_f z)=v::ₘ(v'+1)::ₘcr:=by
  rw [l,t] at hfz'
  exact add_right_cancel (by rw [hfz'];simp only [← singleton_add];abel)
 exact ⟨_,_,_,u.succ,hxyz',htr',i,j,k, (b u).1.trans a4,(a u c).1.trans a0⟩
private lemma _cj {d f w:ℕ} {br c:Multiset ℕ} (b:1≤ f) (e:f≤ d) (hr:_aL d f (w::ₘbr) c):_aL (d+2) (f+1) ((w+2)::ₘbr) (2::ₘc):=by
 have h1:=_W (_aS b e (_bj hr))
 have h2:=_aF 1 (by omega) h1
 rcases h2 with ⟨x,y,z,_,a,g,h,i,j,_,_⟩
 exact ⟨x,y,z,a,g,h,by simpa [add_assoc] using i,by simpa using j⟩
private lemma _bH {d f w v w':ℕ} {br cr:Multiset ℕ} (aq:1≤ f) (hfd:f≤ d) (hr:_J d f (w::ₘw'::ₘbr) (v::ₘcr) w v):_J (d+2) (f+1) (w::ₘ(w'+2)::ₘbr) (v::ₘ2::ₘcr) w v:=by
 rcases hr with ⟨x,y,z,u,ac,am,ak,an,ar,ao,as⟩;rcases _d (ak ▸ mem_cons_self f _) with ⟨g,hg⟩
 rcases _t y u (by rw [ao,an]) with ⟨al,ad,ae⟩
 rcases _af ac am aq ak hg al with ⟨e,ap,au⟩;have a3:oL y e=w':=(_a ap).symm.trans ae;have aa:oL x (y e)=f:=(_a au).symm.trans hg;have o:¬ y.SameCycle e u:=fun h=>ad (ap.trans h).symm
 rcases _bB ac am e with
  ⟨a0,a6,p,q,a7,af,ag,a1,a,_,r⟩
 set ab:=_f x*swap (y e).succ (0:Fin (d+1));set a4:=_f y*swap e.succ (0:Fin (d+1));set a5:=_f z
 have b:fullCycleType ab=(f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
  rw [aa,ak] at p;rw [show d+1 - (f+1)=d - f by omega]
  exact add_right_cancel (by rw [p];simp only [← singleton_add];abel)
 have c:fullCycleType a4=w::ₘ(w'+1)::ₘbr:=by
  rw [a3,an] at q
  exact add_right_cancel (by rw [q];simp only [← singleton_add];abel)
 have i:fullCycleType a5=1::ₘv::ₘcr:=by rw [a7,ar,_D]
 have ah:¬ a4.SameCycle 0 u.succ:=fun h=>(a u o).2 (a1.trans h);have ai:¬ a5.SameCycle 0 u.succ:=fun h=>_b z u h.symm
 rcases _bd a0 a6 0 with
  ⟨a2,a8,a9,s,t,m,_,n,_⟩
 have j:fullCycleType (swap (0:Fin (d+1)).succ 0*_f ab*swap (0:Fin (d+1)).succ 0) =
   (f+1)::ₘMultiset.replicate (d+2 - (f+1)) 1:=by
  rw [a9,b,cons_add]
  have aj:Multiset.replicate (d+1 - (f+1)) 1+{1}=Multiset.replicate (d+2 - (f+1)) 1:=by rw [add_comm,singleton_add,← replicate_succ];congr 1;omega
  rw [aj]
 have k:fullCycleType (swap (0:Fin (d+1)).succ 0*_f a4)=w::ₘ(w'+2)::ₘbr:=by
  rw [af,a3,c] at s
  exact add_right_cancel (by rw [s,show w'+1+1=w'+2 by omega];simp only [← singleton_add];abel)
 have l:fullCycleType (_f a5*swap (0:Fin (d+1)).succ 0)=v::ₘ2::ₘcr:=by
  rw [ag,i] at t
  exact add_right_cancel (by rw [t];simp only [← singleton_add];abel)
 exact ⟨_,_,_,u.succ.succ,a2,a8,j,k,l, (m u.succ ah).1.trans ((a u o).1.trans ao), (n u.succ ai).1.trans ((r u).1.trans as)⟩
private lemma _cL {d f v:ℕ} {br cr:Multiset ℕ} (bf:1≤ f) (hfd:f≤ d) (hv4:4≤ v) (hr:_aL d f br (1::ₘ(v - 3)::ₘcr)):_J (d+2) (f+2) (2::ₘbr) (v::ₘcr) 2 v:=by
 rcases hr with ⟨x,y,z,b4,bd,ba,bg,be⟩;rcases _d (ba ▸ mem_cons_self f _) with ⟨g,hg⟩;rcases _d (be ▸ mem_cons_self 1 _) with ⟨bb,b5⟩;rcases _ag b4 bd bf ba hg bb with ⟨ah,ap,aq⟩;have n:oL z ah=1:=(_a ap).symm.trans b5;have ad:oL x (y ah)=f:=(_a aq).symm.trans hg
 rcases _b7 b4 bd ah with
  ⟨a0,ai,aj,az,ak,b6,b7,_,_,_,_⟩
 set ay:=_f x*swap (y ah).succ (0:Fin (d+1));set ae:=_f y;set a2:=swap ah.succ (0:Fin (d+1))*_f z
 have i:fullCycleType ay=(f+1)::ₘMultiset.replicate (d+1 - (f+1)) 1:=by
  rw [ad,ba] at aj;rw [show d+1 - (f+1)=d - f by omega]
  exact add_right_cancel (by rw [aj];simp only [← singleton_add];abel)
 have a3:fullCycleType ae=1::ₘbr:=by rw [az,bg,_D]
 have l:fullCycleType a2=2::ₘ(v - 3)::ₘcr:=by
  rw [n,be] at ak
  exact add_right_cancel (by rw [ak];simp only [← singleton_add];abel)
 have o:oL a2 0=2:=by rw [b7,n]
 rcases _d (i ▸ mem_cons_self (f+1) _) with ⟨g₁,aw⟩
 rcases _t a2 0 (by rw [o,l]) with ⟨bc,al,b8⟩
 rcases _ag a0 ai (by omega) i aw bc with ⟨ab,a1,ar⟩
 have p:oL a2 ab=v - 3:=(_a a1).symm.trans b8;have af:oL ay (ae ab)=f+1:=(_a ar).symm.trans aw;have r:¬ a2.SameCycle ab 0:=fun h=>al (a1.trans h).symm
 rcases _b7 a0 ai ab with
  ⟨as,b0,am,b1,an,ax,b9,au,ac,_,ao⟩
 set b3:=_f ay*swap (ae ab).succ (0:Fin (d+2));set q:=_f ae;set m:=swap ab.succ (0:Fin (d+2))*_f a2
 have a4:fullCycleType b3=(f+2)::ₘMultiset.replicate (d+2 - (f+2)) 1:=by
  rw [af,i] at am;rw [show d+2 - (f+2)=d+1 - (f+1) by omega]
  exact add_right_cancel (by rw [am];simp only [← singleton_add];abel)
 have a5:fullCycleType q=1::ₘ1::ₘbr:=by rw [b1,a3,_D]
 have a6:fullCycleType m=2::ₘ(v - 2)::ₘcr:=by
  rw [p,l] at an
  exact add_right_cancel (by rw [an,show v - 3+1=v - 2 by omega];simp only [← singleton_add];abel)
 set k:Fin (d+2):=(0:Fin (d+1)).succ;set a:Fin (d+2):=0;have s:¬ q.SameCycle k a:=_b ae 0;have j:=ac 0 r;have t:¬ m.SameCycle k a:=fun hsc=>j.2 (au.trans hsc.symm)
 have b:oL q k=1:=by rw [(ao 0).1,b6]
 have c:oL m k=2:=by rw [j.1,o]
 have e:oL m a=v - 2:=by rw [b9,p];omega
 rcases _b9 as b0 s t with ⟨av,b2,u,w⟩
 have a7:fullCycleType (q*swap k a)=2::ₘbr:=by
  rw [b,ax,a5] at u;have ag:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [ag] at u
  exact add_right_cancel (by rw [u];simp only [← singleton_add];abel)
 have a8:fullCycleType (swap k a*m)=v::ₘcr:=by
  rw [c,e,a6] at w;have ag:({2,v - 2}:Multiset ℕ)={2}+{v - 2}:=rfl;rw [ag] at w
  exact add_right_cancel (by rw [w,show 2+(v - 2)=v by omega];simp only [← singleton_add];abel)
 have a9:oL (q*swap k a) a=2:=by have hsc:=(_l q s a).mpr (Or.inr (SameCycle.refl _ a));rw [← _a hsc,_N q s,b,ax]
 have aa:oL (swap k a*m) a=v:=by have hsc:=(_j m t a).mpr (Or.inr (SameCycle.refl _ a));rw [← _a hsc,_ah m t,c,e];omega
 exact ⟨b3,q*swap k a,swap k a*m,a,av,b2,a4,a7,a8, a9,aa⟩
private lemma _bf {b:Multiset ℕ} (g:∀ x ∈ b,1≤ x) (f:∀ x ∈ b,x≤4):b.card=b.count 1+b.count 2+b.count 3+b.count 4∧b.sum=b.count 1+2*b.count 2+3*b.count 3+4*b.count 4:=by
 have e:=(Multiset.filter_add_not (2≤ ·) b).symm
 have i:b.filter (fun x=>¬ 2≤ x)=Multiset.replicate (b.count 1) 1:=by
  ext x;rw [count_filter,count_replicate]
  by_cases h:x=1
  · subst h;simp
  · simp only [if_neg (Ne.symm h)]
    split_ifs with hx2
    · rfl
    · exact count_eq_zero.mpr (fun hm=>by have:=g x hm;omega)
 rcases _bv
    (fun x hx=>(Multiset.mem_filter.mp hx).2)
    (fun x hx=>f x (Multiset.mem_filter.mp hx).1) with ⟨hge_c,hge_s⟩
 have a:∀ v,2≤ v→(b.filter (2≤ ·)).count v=b.count v:=fun v hv=>by
  rw [count_filter];simp [hv]
 rw [a 2 (by decide),a 3 (by decide),a 4 (by decide)] at hge_c hge_s
 have c:=congrArg Multiset.card e;have d:=congrArg Multiset.sum e;rw [i] at c d
 simp only [card_add,card_replicate,sum_add, sum_replicate,smul_eq_mul,mul_one] at c d
 rw [hge_c] at c;rw [hge_s] at d
 exact ⟨by omega,by omega⟩
private lemma _bh (h:ℕ):∀ {d f:ℕ} {c:Multiset ℕ}, 1≤ f→ f≤ d→ c≠0→(∀ y ∈ c,1≤ y)→ c.sum=d→1+c.card+2*h=f+1→ _aL d f {d} c:=by
 induction h with
 | zero =>
  intro d f c aq a9 ai g b s
  have a5:({d}+c).gcd*c.card≤ d:=by
    have aj:∀ y ∈ c,({d}+c).gcd≤ y:=fun y hy =>
      _a4 (g y hy) (gcd_dvd (mem_add.mpr (Or.inr hy)))
    have:=_e aj;rw [b,mul_comm] at this;exact this
  have ak:=_L (({d}:Multiset ℕ).card+c.card) rfl (by simp) ai
    (by intro x hx;rw [mem_singleton.mp hx];omega) g (by simp) b
    (by simp only [card_singleton];simpa [show 1+c.card - 1=c.card by omega] using a5)
  exact _S rfl (by simp only [card_singleton];omega) (_a5 ak)
 | succ h ih =>
  intro d f c aq a9 ai g b s
  by_cases a0:∃ v ∈ c,3≤ v
  · rcases a0 with ⟨v,a2,hv3⟩;obtain ⟨cr,rfl⟩:=exists_cons_of_mem a2
    have n:∀ y ∈ (v - 2)::ₘcr,1≤ y:=fun y hy=>by
      rcases mem_cons.mp hy with rfl|hy';· omega
      · exact g y (mem_cons_of_mem hy')
    have u:((v - 2)::ₘcr).sum=d - 2:=by rw [sum_cons] at b ⊢;omega
    have t:=ih (d:=d - 2) (f:=f - 2) (c:=(v - 2)::ₘcr)
      (by rw [card_cons] at s;omega) (by omega) (by simp) n u
      (by rw [card_cons] at s ⊢;omega)
    have hl:=_a6 (d:=d - 2) (f:=f - 2) (w:=d - 2) (v:=v - 2) (b_rem:=0) (c_rem:=cr)
      (by rw [card_cons] at s;omega) (by omega) t
    rcases hl with ⟨x,y,z,_,af,ar,as,au,av,_,_⟩
    have ah:d - 2+2=d:=by rw [sum_cons] at b;omega
    have al:f - 2+2=f:=by rw [card_cons] at s;omega
    have am:v - 2+2=v:=by omega
    exact _S ah al ⟨x,y,z,af,ar,as,by simpa [ah] using au,by simpa [am] using av⟩
  · push Not at a0
    have a6:∀ y ∈ c,y≤2:=fun y hy=>by have:=a0 y hy;omega
    have an:=_aE g a6
    have ao:2≤ c.count 2:=by clear * - an b a9 s;omega
    rcases _r (m:=c) (v:=2) (k:=2) ao with ⟨c',e⟩
    have a:c'.card+2=c.card:=by have:=congrArg Multiset.card e;simp only [card_add,card_replicate] at this;omega
    have i:c'.sum+4=d:=by have:=congrArg Multiset.sum e;rw [b] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
    by_cases a1:c'=0
    · subst a1
      have a4:d=4:=by simpa using i.symm
      have ad:f=4:=by
        have:c.card=2:=by simpa using a.symm
        clear * - a9 s a4 this;omega
      rcases _bg with ⟨aa,ab,ac,_,j,o,p,q,r,_⟩
      have ae:c={2,2}:=by simpa using e
      exact _S a4.symm ad.symm ⟨aa,ab,ac,j,o,by simpa using p,
        by simpa [a4] using q,ae ▸ r⟩
    · have n:∀ y ∈ c',1≤ y:=fun y hy=>g y (e ▸ mem_add.mpr (Or.inr hy));have l:1≤ c'.card:=card_pos.mpr a1
      have t:=ih (d:=d - 4) (f:=f - 4) (c:=c')
        (by clear * - s a l;omega) (by clear * - a9 s a l i;omega)
        a1 n (by omega) (by clear * - s a;omega)
      rcases _bg with ⟨aa,ab,ac,ag,j,o,p,q,r,a3⟩
      have ap:=_ac (d:=d - 4) (f:=f - 4) (w:=d - 4) (b_rem:=0)
        (by clear * - s a l;omega)
        (by clear * - a9 s a l i;omega) t
        ag j o p q r a3
      have a4:d - 4+4=d:=by omega
      have ad:f - 4+4=f:=by clear * - s a l;omega
      have a7:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl;have a8:=_S a4 ad ap;rw [a4,add_zero,add_comm c',← a7,← e] at a8;exact a8
private lemma _cv:∀ (d:ℕ) {f:ℕ} {b c:Multiset ℕ}, 2≤ f→ f≤ d→1≤ b.card→1≤ c.card→(∀ x ∈ b,1≤ x)→(∀ y ∈ c,1≤ y∧y≤2)→ b.sum=d→ c.sum=d→ b.card+c.card+2=f+1→ _aL d f b c:=by
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih =>
  intro f b c hf2 ap hb1 hc1 o a0 a j p
  by_cases c7:b.card=1∨c.card=1
  · rcases c7 with b7|b8
    · rcases card_eq_one.mp b7 with ⟨w,rfl⟩
      have ca:w=d:=by simpa using a
      subst ca
      exact _bh 1 (by omega) ap (card_pos.mp (by omega))
        (fun y hy=>(a0 y hy).1) j (by simpa using p)
    · rcases card_eq_one.mp b8 with ⟨v,rfl⟩
      have cb:v=d:=by simpa using j
      subst cb
      exact _bj (_bh 1 (by omega) ap (card_pos.mp (by omega))
        o a (by simpa [add_comm] using p))
  · have a2:2≤ b.card:=by omega
    have ae:2≤ c.card:=by omega
    have bb:=_aE (fun y hy=>(a0 y hy).1) (fun y hy=>(a0 y hy).2)
    have q:c.count 2=b.card+(d - f)+1:=by clear * - bb j ap p;omega
    by_cases an:∃ u ∈ b+c,Odd u
    ·
      by_cases h5:∃ w ∈ b,5≤ w
      · rcases h5 with ⟨w,ah,hw5⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem ah
        have c8:3≤ c.count 2:=by clear * - q a2;omega
        rcases _r (m:=c) (v:=2) (k:=2) (by omega) with ⟨c',i⟩
        have aq:2 ∈ c':=count_pos.mp (by
          have:=congrArg (Multiset.count 2) i
          simp only [count_add,count_replicate_self] at this;omega)
        have aj:∃ u ∈ ((w - 4)::ₘbr)+c',Odd u:=by
          rcases an with ⟨u,ai,l⟩;rcases mem_add.mp ai with bz|bs
          · rcases mem_cons.mp bz with cf|hub'
            · rw [cf] at l
              exact ⟨w - 4,mem_add.mpr (Or.inl (mem_cons_self _ _)),
                by rcases l with ⟨m,hm⟩;exact ⟨m - 2,by omega⟩⟩
            · exact ⟨u,mem_add.mpr (Or.inl (mem_cons_of_mem hub')),l⟩
          · rw [i] at bs;rcases mem_add.mp bs with h2|huc'
            · have:=(mem_replicate.mp h2).2;rcases l with ⟨m,hm⟩;omega
            · exact ⟨u,mem_add.mpr (Or.inr huc'),l⟩
        have af:(((w - 4)::ₘbr)+c').gcd=1:=by rcases aj with ⟨u,b9,ba⟩;exact _am (mem_add.mpr (Or.inr aq)) b9 ba
        have e:c'.card+2=c.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
        have s:c'.sum+4=d:=by have:=congrArg Multiset.sum i;rw [j] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
        have be:=_L (((w - 4)::ₘbr).card+c'.card) (d:=d - 4) rfl
          (by simp) (_y aq)
          (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (mem_cons_of_mem hx')))
          (fun y hy=>(a0 y (i ▸ mem_add.mpr (Or.inr hy))).1)
          (by rw [sum_cons] at a ⊢;omega) (by omega)
          (by rw [af,one_mul,card_cons] at *;clear * - p e ap s;omega)
        rcases _bg with ⟨bt,bu,bv,ao,a1,a6,a7,a8,a9,aa⟩
        have bf:_aL (d - 4) (f - 4) ((w - 4)::ₘbr) c' :=
          _S rfl (by rw [card_cons] at p ⊢;clear * - p e;omega)
            (_a5 be)
        have bg:=_ac (d:=d - 4) (f:=f - 4)
          (by clear * - p a2 bb q;omega)
          (by clear * - ap p a2 bb q;omega) bf ao a1 a6 a7 a8 a9 aa
        have a3:=_S (d':=d) (f':=f) (by omega) (by clear * - p a2 bb q;omega) bg
        have bh:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl
        rw [show w - 4+4=w by omega,add_zero,add_comm c',← bh,← i] at a3
        exact a3
      · push Not at h5
        have az:∀ x ∈ b,x≤4:=fun x hx=>by have:=h5 x hx;omega
        have ag:=_bf o az
        have ak:2*b.count 4+b.count 3=b.count 1+2*(d - f)+2+c.count 1:=by clear * - ag a bb j q;omega
        by_cases bd:3≤ b.count 3
        · rcases _r (m:=b) (v:=3) (k:=3) bd with ⟨br,n⟩
          have cc:4≤ c.count 2:=by
            have:3≤ b.card:=by clear * - ag bd;omega
            clear * - q this;omega
          rcases _r (m:=c) (v:=2) (k:=4) cc with ⟨c',i⟩
          have g:br.card+3=b.card:=by have:=congrArg Multiset.card n;simp only [card_add,card_replicate] at this;omega
          have t:br.sum+9=d:=by have:=congrArg Multiset.sum n;rw [a] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
          have e:c'.card+4=c.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
          have s:c'.sum+8=d:=by have:=congrArg Multiset.sum i;rw [j] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
          have a4:c'≠0:=by intro h0;subst h0;simp at s;omega
          have a5:1≤ c'.card:=card_pos.mpr a4
          have af:((1::ₘbr)+c').gcd=1 :=
            _M (mem_add.mpr (Or.inl (mem_cons_self 1 br)))
          have be:=_L ((1::ₘbr).card+c'.card) (d:=d - 8) rfl
            (by simp) a4
            (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (n ▸ mem_add.mpr (Or.inr hx'))))
            (fun y hy=>(a0 y (i ▸ mem_add.mpr (Or.inr hy))).1)
            (by rw [sum_cons];omega) (by omega)
            (by rw [af,one_mul,card_cons];clear * - p g e ap t;omega)
          rcases _c2 with ⟨bt,bu,bv,ao,a1,a6,a7,a8,a9,aa⟩
          have bf:_aL (d - 8) (f - 8) (1::ₘbr) c' :=
            _S rfl (by rw [card_cons];clear * - p g e;omega)
              (_a5 be)
          have bg:=_ac (d:=d - 8) (f:=f - 8)
            (by clear * - p g e a5;omega)
            (by clear * - ap p g e t;omega) bf ao a1 a6 a7 a8 a9 aa
          have a3:=_S (d':=d) (f':=f) (by omega)
            (by clear * - p g e a5;omega) bg
          have bi:Multiset.replicate 3 3=(3::ₘ({3,3}:Multiset ℕ)):=rfl;have bj:Multiset.replicate 4 2=({2,2,2,2}:Multiset ℕ):=rfl
          rw [show (1+2)::ₘ(br+{3,3})=b by rw [n,bi];simp only [← singleton_add];abel,
            show c'+{2,2,2,2}=c by rw [add_comm,← bj,← i]] at a3
          exact a3
        · by_cases bq:2≤ b.count 4
          · rcases _r (m:=b) (v:=4) (k:=2) bq with ⟨br,n⟩
            have c8:3≤ c.count 2:=by clear * - q a2;omega
            rcases _r (m:=c) (v:=2) (k:=3) c8 with ⟨c',i⟩
            have g:br.card+2=b.card:=by have:=congrArg Multiset.card n;simp only [card_add,card_replicate] at this;omega
            have t:br.sum+8=d:=by have:=congrArg Multiset.sum n;rw [a] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
            have e:c'.card+3=c.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
            have s:c'.sum+6=d:=by have:=congrArg Multiset.sum i;rw [j] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
            have aj:∃ u ∈ (2::ₘbr)+c',Odd u:=by
              rcases an with ⟨u,ai,l⟩;rcases mem_add.mp ai with bz|bs
              · rw [n] at bz;rcases mem_add.mp bz with h4|hub'
                · have:=(mem_replicate.mp h4).2;rcases l with ⟨m,hm⟩;omega
                · exact ⟨u,mem_add.mpr (Or.inl (mem_cons_of_mem hub')),l⟩
              · rw [i] at bs;rcases mem_add.mp bs with h2|huc'
                · have:=(mem_replicate.mp h2).2;rcases l with ⟨m,hm⟩;omega
                · exact ⟨u,mem_add.mpr (Or.inr huc'),l⟩
            have af:((2::ₘbr)+c').gcd=1:=by
              rcases aj with ⟨u,b9,ba⟩
              exact _am
                (mem_add.mpr (Or.inl (mem_cons_self 2 br))) b9 ba
            have a4:c'≠0:=by intro h0;subst h0;simp at s;omega
            have a5:1≤ c'.card:=card_pos.mpr a4
            have be:=_L ((2::ₘbr).card+c'.card) (d:=d - 6) rfl
              (by simp) a4
              (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (n ▸ mem_add.mpr (Or.inr hx'))))
              (fun y hy=>(a0 y (i ▸ mem_add.mpr (Or.inr hy))).1)
              (by rw [sum_cons];omega) (by omega)
              (by rw [af,one_mul,card_cons];clear * - p g e ap t;omega)
            rcases _c1 with ⟨bt,bu,bv,ao,a1,a6,a7,a8,a9,aa⟩
            have bf:_aL (d - 6) (f - 6) (2::ₘbr) c' :=
              _S rfl (by rw [card_cons];clear * - p g e;omega)
                (_a5 be)
            have bg:=_ac (d:=d - 6) (f:=f - 6)
              (by clear * - p g e a5;omega)
              (by clear * - ap p g e t;omega) bf ao a1 a6 a7 a8 a9 aa
            have a3:=_S (d':=d) (f':=f) (by omega)
              (by clear * - p g e a5;omega) bg
            have ar:Multiset.replicate 2 4=(4::ₘ({4}:Multiset ℕ)):=rfl;have as:Multiset.replicate 3 2=({2,2,2}:Multiset ℕ):=rfl
            rw [show (2+2)::ₘ(br+{4})=b by rw [n,ar];simp only [← singleton_add];abel,
              show c'+{2,2,2}=c by rw [add_comm,← as,← i]] at a3
            exact a3
          · by_cases hs:f< d
            · have hs1:d - f=1:=by clear * - ak bd bq hs;omega
              have bk:b.count 4=1:=by clear * - ak bd bq hs;omega
              have bl:4 ∈ b:=count_pos.mp (by omega)
              have b1:2 ∈ c:=count_pos.mp (by clear * - q a2;omega)
              obtain ⟨br,rfl⟩:=exists_cons_of_mem bl;obtain ⟨cr,rfl⟩:=exists_cons_of_mem b1
              have r:=ih (d - 2) (by rw [sum_cons] at a;omega)
                (f:=f - 1) (b:=2::ₘbr) (c:=cr)
                (by clear * - p a2 ae;omega) (by omega) (by simp)
                (by rw [card_cons] at ae;omega)
                (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (mem_cons_of_mem hx')))
                (fun y hy=>a0 y (mem_cons_of_mem hy))
                (by rw [sum_cons] at a ⊢;omega)
                (by rw [sum_cons] at j;omega)
                (by simp only [card_cons] at p ⊢;omega)
              have a3:=_cj (d:=d - 2) (f:=f - 1) (by clear * - p a2 ae;omega) (by omega) r
              exact _S (by rw [sum_cons] at a;omega) (by clear * - p a2 ae;omega) a3
            · have b2:f=d:=by omega
              subst f
              by_cases h2b:2 ∈ b
              · have b1:2 ∈ c:=count_pos.mp (by clear * - q a2;omega)
                obtain ⟨br,rfl⟩:=exists_cons_of_mem h2b;obtain ⟨cr,rfl⟩:=exists_cons_of_mem b1
                have r:=ih (d - 2) (by rw [sum_cons] at a;omega)
                  (f:=d - 2) (b:=br) (c:=cr)
                  (by clear * - p a2 ae;omega) le_rfl
                  (by rw [card_cons] at a2;omega) (by rw [card_cons] at ae;omega)
                  (fun x hx=>o x (mem_cons_of_mem hx))
                  (fun y hy=>a0 y (mem_cons_of_mem hy))
                  (by rw [sum_cons] at a;omega)
                  (by rw [sum_cons] at j;omega)
                  (by rw [card_cons,card_cons] at p;omega)
                have aq:2 ∈ cr:=count_pos.mp (by
                  have:=count_cons_self 2 cr
                  clear * - q a2 this;omega)
                obtain ⟨cr',rfl⟩:=exists_cons_of_mem aq;rcases _al r with ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩
                exact _S (by rw [sum_cons] at a;omega)
                  (by rw [sum_cons] at a;omega) ⟨x,y,z,ad,av,aw,ax,ay⟩
              · by_cases bw:1 ∈ b
                · have b1:2 ∈ c:=count_pos.mp (by clear * - q a2;omega)
                  obtain ⟨br,rfl⟩:=exists_cons_of_mem bw;obtain ⟨cr,rfl⟩:=exists_cons_of_mem b1
                  have r:=ih (d - 1) (by rw [sum_cons] at a;omega)
                    (f:=d - 1) (b:=br) (c:=1::ₘcr)
                    (by clear * - p a2 ae;omega) le_rfl
                    (by rw [card_cons] at a2;omega) (by simp)
                    (fun x hx=>o x (mem_cons_of_mem hx))
                    (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>a0 y (mem_cons_of_mem hy')))
                    (by rw [sum_cons] at a;omega)
                    (by rw [sum_cons] at j ⊢;omega)
                    (by simp only [card_cons] at p ⊢;omega)
                  rcases _aS (d:=d - 1) (f:=d - 1) (by clear * - p a2 ae;omega) le_rfl r with
                    ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩
                  exact _S (by rw [sum_cons] at a;omega)
                    (by rw [sum_cons] at a;omega) ⟨x,y,z,ad,av,aw,ax,ay⟩
                · by_cases bx:1 ∈ c
                  · have bk:b.count 4=1:=by have bc:b.count 1=0:=count_eq_zero.mpr bw;have au:1≤ c.count 1:=count_pos.mpr bx;clear * - ak bd bq bc au;omega
                    have bl:4 ∈ b:=count_pos.mp (by omega)
                    obtain ⟨br,rfl⟩:=exists_cons_of_mem bl;obtain ⟨cr,rfl⟩:=exists_cons_of_mem bx
                    have r:=ih (d - 1) (by rw [sum_cons] at a;omega)
                     (f:=d - 1) (b:=3::ₘbr) (c:=cr)
                     (by clear * - p a2 ae;omega) le_rfl
                     (by simp) (by rw [card_cons] at ae;omega)
                     (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (mem_cons_of_mem hx')))
                     (fun y hy=>a0 y (mem_cons_of_mem hy))
                     (by rw [sum_cons] at a ⊢;omega)
                     (by rw [sum_cons] at j;omega)
                     (by simp only [card_cons] at p ⊢;omega)
                    rcases _W (_aS (d:=d - 1) (f:=d - 1) (by clear * - p a2 ae;omega) le_rfl (_bj r)) with
                     ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩
                    exact _S (by rw [sum_cons] at a;omega)
                     (by rw [sum_cons] at a;omega) ⟨x,y,z,ad,av,aw,ax,ay⟩
                  · have bc:b.count 1=0:=count_eq_zero.mpr bw;have c0:b.count 2=0:=count_eq_zero.mpr h2b;have b3:c.count 1=0:=count_eq_zero.mpr bx
                    have al:b.count 3=2:=by clear * - ak ag a2 bc c0 b3 bd bq;omega
                    have b0:b.count 4=0:=by clear * - ak bc b3 al;omega
                    have c1:d=6:=by clear * - ag a bc c0 al b0;omega
                    have bm:b={3,3}:=by
                     have b4:∀ x ∈ b,x=3:=fun x hx=>by
                      have h1:=o x hx;have h4:=az x hx;have cd:x≠1:=fun h=>bw (h ▸ hx);have c9:x≠2:=fun h=>h2b (h ▸ hx)
                      have hn4:x≠4:=fun h=>by
                       have:=count_pos.mpr (h ▸ hx);omega
                      omega
                     rw [_h b4,show b.card=2 by clear * - ag bc c0 al b0;omega];rfl
                    have bn:c={2,2,2}:=by
                     have b4:∀ y ∈ c,y=2:=fun y hy=>by
                      have:=a0 y hy;have cd:y≠1:=fun h=>bx (h ▸ hy);omega
                     rw [_h b4,show c.card=3 by clear * - bb j b3 c1;omega];rfl
                    rcases _W _ci with ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩;exact _S c1.symm c1.symm ⟨x,y,z,ad,av,aw,bm.symm ▸ ax,bn.symm ▸ ay⟩
    · push Not at an
      have ab:∀ x ∈ b,Even x:=fun x hx =>
        not_odd_iff_even.mp (an x (mem_add.mpr (Or.inl hx)))
      have ac:∀ y ∈ c,y=2:=fun y hy=>by
        have c2:=not_odd_iff_even.mp (an y (mem_add.mpr (Or.inr hy)));have:=a0 y hy;rcases c2 with ⟨m,hm⟩;omega
      have am:∀ x ∈ b,2≤ x:=fun x hx=>by
        have:=o x hx;rcases ab x hx with ⟨m,hm⟩;omega
      have bl:∃ w ∈ b,4≤ w:=by
        by_contra hno;push Not at hno
        have h2b:∀ x ∈ b,x=2:=fun x hx=>by
          have:=am x hx;have:=hno x hx;rcases ab x hx with ⟨m,hm⟩;omega
        have ce:b.sum=2*b.card:=by rw [_h h2b];simp [mul_comm]
        have b5:c.sum=2*c.card:=by rw [_h ac];simp [mul_comm]
        clear * - ce b5 a j ap p;omega
      rcases bl with ⟨w,ah,cg⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem ah
      have b1:2 ∈ c:=by
        have bo:c≠0:=card_pos.mp (by omega)
        rcases exists_mem_of_ne_zero bo with ⟨y,hy⟩;exact ac y hy ▸ hy
      obtain ⟨cr,rfl⟩:=exists_cons_of_mem b1
      by_cases hs:f< d
      · have r:=ih (d - 2) (by rw [sum_cons] at a;omega)
          (f:=f - 1) (b:=(w - 2)::ₘbr) (c:=cr)
          (by clear * - p a2 ae;omega) (by omega) (by simp) (by rw [card_cons] at ae;omega)
          (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>o x (mem_cons_of_mem hx')))
          (fun y hy=>a0 y (mem_cons_of_mem hy))
          (by rw [sum_cons] at a ⊢;omega)
          (by rw [sum_cons] at j;omega)
          (by simp only [card_cons] at p ⊢;omega)
        have a3:=_cj (d:=d - 2) (f:=f - 1) (by clear * - p a2 ae;omega) (by omega) r
        have bp:_aL d f ((w - 2+2)::ₘbr) (2::ₘcr) :=
          _S (by rw [sum_cons] at a;omega) (by clear * - p a2 ae;omega) a3
        rwa [show w - 2+2=w by omega] at bp
      · have b2:f=d:=by omega
        subst f
        have c3:2 ∈ br:=by
          by_contra c9
          have c4:∀ x ∈ br,4≤ x:=fun x hx=>by
            have:=am x (mem_cons_of_mem hx);have c2:=ab x (mem_cons_of_mem hx);have hne:x≠2:=fun h=>c9 (h ▸ hx);rcases c2 with ⟨m,hm⟩;omega
          have c5:=_e c4
          have b5:(2::ₘcr).sum=2*(2::ₘcr).card:=by rw [_h ac];simp;omega
          rw [sum_cons] at a;rw [card_cons] at p a2;clear * - c5 a b5 j p a2 cg;omega
        obtain ⟨br',rfl⟩:=exists_cons_of_mem c3
        have c6:2 ∈ cr:=by
          have b6:cr≠0:=card_pos.mp (by rw [card_cons] at ae;omega)
          rcases exists_mem_of_ne_zero b6 with ⟨y,hy⟩;exact ac y (mem_cons_of_mem hy) ▸ hy
        obtain ⟨cr',rfl⟩:=exists_cons_of_mem c6
        have r:=ih (d - 2) (by rw [sum_cons,sum_cons] at a;omega)
          (f:=d - 2) (b:=w::ₘbr') (c:=2::ₘcr')
          (by clear * - p a2 ae;omega) le_rfl (by simp) (by simp)
          (fun x hx=>by
            rcases mem_cons.mp hx with rfl|hx'
            · omega
            · exact o x (mem_cons_of_mem (mem_cons_of_mem hx')))
          (fun y hy=>a0 y (mem_cons_of_mem hy))
          (by simp only [sum_cons] at a ⊢;omega)
          (by simp only [sum_cons] at j ⊢;omega)
          (by simp only [card_cons] at p ⊢;omega)
        rcases _al r with ⟨x,y,z,_,ad,av,aw,ax,ay,_,_⟩
        exact _S (by rw [sum_cons,sum_cons] at a;omega)
          (by rw [sum_cons,sum_cons] at a;omega)
          ⟨x,y,z,ad,av,aw,by rw [ax,cons_swap],ay⟩
private lemma _ae (h:ℕ):∀ {d f:ℕ} {b c:Multiset ℕ}, 1≤ h→2≤ f→ f≤ d→ b≠0→ c≠0→(∀ x ∈ b,1≤ x)→(∀ y ∈ c,1≤ y)→ b.sum=d→ c.sum=d→ b.card+c.card+2*h=f+1→ _aL d f b c:=by
 induction h with
 | zero=>intro _ _ _ _ hh;omega
 | succ h ih =>
  intro d f b c _ d4 al d5 d6 r s n p aq
  by_cases c3:b.card=1∨c.card=1
  · rcases c3 with dk|dl
    · rcases card_eq_one.mp dk with ⟨w,rfl⟩
      have d8:w=d:=by simpa using n
      subst d8
      exact _bh (h+1) (by omega) al d6 s p (by simpa using aq)
    · rcases card_eq_one.mp dl with ⟨v,rfl⟩
      have d9:v=d:=by simpa using p
      subst d9
      exact _bj (_bh (h+1) (by omega) al d5 r n (by simpa [add_comm] using aq))
  · have cd:2≤ b.card:=by have:=card_pos.mpr d5;omega
    have ce:2≤ c.card:=by have:=card_pos.mpr d6;omega
    by_cases dh:h=0
    · subst dh
      by_cases aa:(∃ w ∈ b,3≤ w)∧(∃ v ∈ c,3≤ v)
      ·
        by_cases b5:2 ∣ (b+c).gcd
        · rcases aa with ⟨⟨w,an,dm⟩,⟨v,bj,dn⟩⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem an;obtain ⟨cr,rfl⟩:=exists_cons_of_mem bj
          have ac:∀ x ∈ (w::ₘbr)+(v::ₘcr),2 ∣ x:=fun x hx =>
            b5.trans (gcd_dvd hx)
          have hw4:4≤ w:=by rcases ac w (mem_add.mpr (Or.inl (mem_cons_self _ _))) with ⟨m,hm⟩;omega
          have hv4:4≤ v:=by rcases ac v (mem_add.mpr (Or.inr (mem_cons_self _ _))) with ⟨m,hm⟩;omega
          have hs1:f< d:=by
            have cf:∀ x ∈ br+cr,2≤ x:=fun x hx=>by
              have ag:x ∈ (w::ₘbr)+(v::ₘcr):=by
                rcases mem_add.mp hx with h|h
                · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                · exact mem_add.mpr (Or.inr (mem_cons_of_mem h))
              rcases ac x ag with ⟨m,hm⟩
              have bo:1≤ x:=by
                rcases mem_add.mp ag with h|h
                · exact r x h
                · exact s x h
              omega
            have cg:=_e cf;rw [sum_add,card_add] at cg;rw [sum_cons] at n p;rw [card_cons,card_cons] at aq;omega
          set B0:=(w - 3)::ₘbr;set C0:=(v - 3)::ₘcr;set g0:=(B0+C0).gcd
          have ar:Odd g0:=by
            have ch:g0 ∣ w - 3:=gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _)))
            have b9:Odd (w - 3):=by
              rcases ac w (mem_add.mpr (Or.inl (mem_cons_self _ _))) with ⟨m,hm⟩
              exact ⟨m - 2,by omega⟩
            exact Odd.of_dvd_nat b9 ch
          have ba:g0*(B0.card+C0.card - 1)≤ d - 3:=by
            have bp:Nat.Coprime 2 g0:=by rcases ar with ⟨m,hm⟩;rw [hm,Nat.coprime_two_left];exact ⟨m,rfl⟩
            have aj:∀ x ∈ br+cr,2*g0≤ x:=fun x hx=>by
              have da:2 ∣ x:=ac x (by
                rcases mem_add.mp hx with h|h
                · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                · exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
              have db:g0 ∣ x:=gcd_dvd (by
                rcases mem_add.mp hx with h|h
                · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                · exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
              have bq:0< x:=by
                rcases mem_add.mp hx with h|h
                · exact r x (mem_cons_of_mem h)
                · exact s x (mem_cons_of_mem h)
              exact _a4 bq (bp.mul_dvd_of_dvd_of_dvd da db)
            have a9:=_e aj
            have d0:g0≤ w - 3:=_a4 (by omega)
              (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
            have d1:g0≤ v - 3:=_a4 (by omega)
              (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _))))
            have bb:g0+3≤ w:=by omega
            have bc:g0+3≤ v:=by omega
            rw [sum_add] at a9;rw [sum_cons] at n p;simp only [B0,C0,card_cons,card_add] at a9 ⊢
            have ci:2*(g0*(br.card+cr.card+1)+3)≤2*d:=by nlinarith only [a9,bb,bc,n,p]
            rw [show br.card+1+(cr.card+1) - 1=br.card+cr.card+1 by omega]
            omega
          have cj:=_L (B0.card+C0.card) (d:=d - 3) rfl
            (by simp [B0]) (by simp [C0])
            (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>r x (mem_cons_of_mem ag)))
            (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>s y (mem_cons_of_mem hy')))
            (by simp [B0];rw [sum_cons] at n;omega)
            (by simp [C0];rw [sum_cons] at p;omega) ba
          have ck:_aL (d - 3) (f - 2) B0 C0 :=
            _S rfl (by simp only [B0,C0,card_cons] at *;omega) (_a5 cj)
          have h1:=_a6 (d:=d - 3) (f:=f - 2) (by omega) (by omega) ck
          have h2:=_aF 1 (d:=d - 3+2) (f:=f - 2+2) (by omega) h1
          rcases h2 with ⟨x,y,z,_,ao,c6,c7,bk,bl,_,_⟩
          exact _S (by omega) (by omega)
            ⟨x,y,z,ao,c6,c7,by rwa [show w - 3+2+1=w by omega] at bk,
              by rwa [show v - 3+2+1=v by omega] at bl⟩
        ·
          have as:(∃ u ∈ b,Odd u)∨(∃ u ∈ c,Odd u):=by
            by_contra hno;push Not at hno
            apply b5;rw [Multiset.dvd_gcd];intro x hx;rcases mem_add.mp hx with h|h
            · rcases not_odd_iff_even.mp (hno.1 x h) with ⟨m,rfl⟩;exact ⟨m,by omega⟩
            · rcases not_odd_iff_even.mp (hno.2 x h) with ⟨m,rfl⟩;exact ⟨m,by omega⟩
          have b3:∀ (X Y:Multiset ℕ),2≤ X.card→2≤ Y.card →
              (∀ x ∈ X,1≤ x)→(∀ y ∈ Y,1≤ y)→ X.sum=d→ Y.sum=d →
              X.card+Y.card+2=f+1 →
              (∃ w ∈ X,3≤ w)→(∃ v ∈ Y,3≤ v)→(∃ u ∈ X,Odd u) →
              _aL d f X Y:=by
            intro X Y ab di b6 d7 b7 b2 g ⟨wX,hwX_m,hwX3⟩ ⟨vY,hvY_m,hvY3⟩ ⟨u,hu_m,hu_odd⟩;obtain ⟨Yr,rfl⟩:=exists_cons_of_mem hvY_m;set Y0:=(vY - 2)::ₘYr
            have j:∀ (w0:ℕ) (Xr:Multiset ℕ),X=w0::ₘXr→3≤ w0 →
                (((w0 - 2)::ₘXr)+Y0).gcd*(X.card+(vY::ₘYr).card - 1)≤ d - 2 →
                _aL d f X (vY::ₘYr):=by
              intro w0 Xr l hw03 dj
              have cj:=_L (((w0 - 2)::ₘXr).card+Y0.card) (d:=d - 2) rfl
                (by simp) (by simp [Y0])
                (fun x hx=>by
                  rcases mem_cons.mp hx with rfl|ag;· omega
                  · exact b6 x (l ▸ mem_cons_of_mem ag))
                (fun y hy=>by
                  rcases mem_cons.mp hy with rfl|hy';· omega
                  · exact d7 y (mem_cons_of_mem hy'))
                (by rw [l,sum_cons] at b7;simp;omega)
                (by rw [sum_cons] at b2;simp [Y0];omega)
                (by simpa [l,Y0] using dj)
              have ck:_aL (d - 2) (f - 2) ((w0 - 2)::ₘXr) Y0 :=
                _S rfl (by simp only [Y0,card_cons] at *;rw [l,card_cons] at g;omega)
                  (_a5 cj)
              rcases _a6 (d:=d - 2) (f:=f - 2) (by omega) (by omega) ck with
                ⟨x,y,z,_,ao,c6,c7,bk,bl,_,_⟩
              have cl:d - 2+2=d:=by rw [sum_cons] at b2;omega
              have bd:f - 2+2=f:=by omega
              rw [show w0 - 2+2=w0 by omega,← l] at bk
              rw [show vY - 2+2=vY by omega] at bl
              exact _S cl bd ⟨x,y,z,ao,c6,c7,bk,bl⟩
            by_cases cy:1 ∈ X
            · obtain ⟨Xr,l⟩:=exists_cons_of_mem hwX_m
              have cm:1 ∈ Xr:=by
                rw [l] at cy
                exact (mem_cons.mp cy).elim (fun h=>by omega) (fun h=>h)
              have bs:(((wX - 2)::ₘXr)+Y0).gcd=1 :=
                _M (mem_add.mpr (Or.inl (mem_cons_of_mem cm)))
              exact j wX Xr l hwX3 (by rw [bs,one_mul];omega)
            · by_cases cz:2 ∈ X
              · obtain ⟨Xr,l⟩:=exists_cons_of_mem hwX_m
                have cn:2 ∈ Xr:=by
                  rw [l] at cz
                  exact (mem_cons.mp cz).elim (fun h=>by omega) (fun h=>h)
                have au:∃ z ∈ (wX - 2)::ₘXr,Odd z:=by
                  rw [l] at hu_m;rcases mem_cons.mp hu_m with dp|hu'
                  · rw [dp] at hu_odd
                    exact ⟨wX - 2,mem_cons_self _ _,by rcases hu_odd with ⟨m,hm⟩;exact ⟨m - 1,by omega⟩⟩
                  · exact ⟨u,mem_cons_of_mem hu',hu_odd⟩
                rcases au with ⟨z0,c8,c9⟩
                have bs:(((wX - 2)::ₘXr)+Y0).gcd=1 :=
                  _am
                    (mem_add.mpr (Or.inl (mem_cons_of_mem cn)))
                    (mem_add.mpr (Or.inl c8)) c9
                exact j wX Xr l hwX3 (by rw [bs,one_mul];omega)
              · have ak:∀ x ∈ X,3≤ x:=fun x hx=>by
                  have:=b6 x hx;have hn1:x≠1:=fun h=>cy (h ▸ hx);have hn2:x≠2:=fun h=>cz (h ▸ hx);omega
                obtain ⟨Xr,l⟩:=exists_cons_of_mem hu_m;have co:3≤ u:=ak u hu_m
                by_cases bi:u=3
                · have bs:(((u - 2)::ₘXr)+Y0).gcd=1 :=
                    _M (by rw [bi];exact mem_add.mpr (Or.inl (mem_cons_self 1 Xr)))
                  exact j u Xr l co (by rw [bs,one_mul];omega)
                · have be:Xr≠0:=card_pos.mp (by rw [l,card_cons] at ab;omega)
                  rcases exists_mem_of_ne_zero be with ⟨w2,b8⟩;have bt:3≤ w2:=ak w2 (l ▸ mem_cons_of_mem b8);obtain ⟨R,rfl⟩:=exists_cons_of_mem b8;set g1:=(((u - 2)::ₘw2::ₘR)+Y0).gcd;set g2:=(((w2 - 2)::ₘu::ₘR)+Y0).gcd
                  have cp:Nat.Coprime g1 g2:=by
                    rw [Nat.coprime_iff_gcd_eq_one];set k:=Nat.gcd g1 g2;have dc:k ∣ g1:=Nat.gcd_dvd_left g1 g2;have cq:k ∣ g2:=Nat.gcd_dvd_right g1 g2;have cs:k ∣ u - 2:=dc.trans (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))));have bu:k ∣ u:=cq.trans (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
                    have av:k ∣ 2:=by rw [show 2=u - (u - 2) by omega];exact Nat.dvd_sub bu cs
                    have bf:Odd k:=Odd.of_dvd_nat hu_odd bu
                    have d2:k≤2:=le_of_dvd (by decide) av
                    rcases bf with ⟨m,hm⟩;omega
                  by_cases c4:g1=1
                  · exact j u (w2::ₘR) l co (by change g1*_≤ _;rw [c4,one_mul];omega)
                  · by_cases c5:g2=1
                    · exact j w2 (u::ₘR) (by rw [l,cons_swap]) bt
                       (by change g2*_≤ _;rw [c5,one_mul];omega)
                    · have aw:Odd g1:=Odd.of_dvd_nat (by rcases hu_odd with ⟨m,hm⟩;exact ⟨m - 1,by omega⟩)
                       (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
                      have ax:Odd g2:=Odd.of_dvd_nat hu_odd
                       (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
                      have d3:3≤ g1:=by rcases aw with ⟨m,hm⟩;omega
                      have bv:3≤ g2:=by rcases ax with ⟨m,hm⟩;omega
                      have bg:∀ x ∈ R+Y0,g1*g2≤ x:=fun x hx=>by
                       have h1:g1 ∣ x:=gcd_dvd (by
                        rcases mem_add.mp hx with h|h
                        · exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem h)))
                        · exact mem_add.mpr (Or.inr h))
                       have h2:g2 ∣ x:=gcd_dvd (by
                        rcases mem_add.mp hx with h|h
                        · exact mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_of_mem h)))
                        · exact mem_add.mpr (Or.inr h))
                       have bo:0< x:=by
                        rcases mem_add.mp hx with h|h
                        · exact b6 x (l ▸ mem_cons_of_mem (mem_cons_of_mem h))
                        · rcases mem_cons.mp h with rfl|hy';· omega
                          · exact d7 x (mem_cons_of_mem hy')
                       exact _a4 bo (cp.mul_dvd_of_dvd_of_dvd h1 h2)
                      have ah:=_e bg
                      have ct:g1≤ u - 2:=_a4 (by omega)
                       (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
                      have bh:g1≤ w2:=_a4 (by omega)
                       (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_of_mem (mem_cons_self _ _)))))
                      rw [sum_add,card_add] at ah;rw [l,sum_cons,sum_cons] at b7;rw [sum_cons] at b2
                      have cu:Y0.sum+2=d:=by simp [Y0];omega
                      have cv:Y0.card=(vY::ₘYr).card:=by simp [Y0]
                      have ay:g1+2≤ u:=by omega
                      rw [l,card_cons,card_cons] at ab
                      have dd:3*g1≤ g1*g2:=by rw [mul_comm 3 g1];exact mul_le_mul_left g1 bv
                      have bw:(R.card+Y0.card)*(3*g1)≤ R.sum+Y0.sum :=
                       le_trans (mul_le_mul_left _ dd) ah
                      have ci:2*(g1*(R.card+Y0.card+1)+2)≤2*d:=by nlinarith only [bw,ay,bh,b7,cu]
                      have cw:g1*(R.card+1+1+(vY::ₘYr).card - 1)≤ d - 2:=by
                       rw [← cv,show R.card+1+1+Y0.card - 1=R.card+Y0.card+1 by omega]
                       omega
                      exact j u (w2::ₘR) l co (by
                       change g1*(X.card+(vY::ₘYr).card - 1)≤ d - 2
                       rw [l,card_cons,card_cons];exact cw)
          rcases as with bm|bn
          · exact b3 b c cd ce r s n p aq aa.1 aa.2 bm
          · exact _bj (b3 c b ce cd s r p n (by omega) aa.2 aa.1 bn)
      ·
        by_cases a3:∀ y ∈ c,y≤2
        · exact _cv d d4 al (by omega) (by omega) r
            (fun y hy=>⟨s y hy,a3 y hy⟩) n p aq
        · have ae:∀ x ∈ b,x≤2:=by
            intro x hx;by_contra hgt;apply a3;intro y hy;by_contra hgt2
            exact aa ⟨⟨x,hx,by omega⟩,⟨y,hy,by omega⟩⟩
          exact _bj (_cv d d4 al (by omega) (by omega) s
            (fun x hx=>⟨r x hx,ae x hx⟩) p n (by omega))
    ·
      have a0:1≤ h:=by omega
      by_cases aa:(∃ w ∈ b,3≤ w)∧(∃ v ∈ c,3≤ v)
      · rcases aa with ⟨⟨w,an,dm⟩,⟨v,bj,dn⟩⟩;obtain ⟨br,rfl⟩:=exists_cons_of_mem an;obtain ⟨cr,rfl⟩:=exists_cons_of_mem bj
        have a1:=ih (d:=d - 2) (f:=f - 2) (b:=(w - 2)::ₘbr) (c:=(v - 2)::ₘcr)
          a0 (by rw [card_cons,card_cons] at aq;omega)
          (by omega) (by simp) (by simp)
          (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>r x (mem_cons_of_mem ag)))
          (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>s y (mem_cons_of_mem hy')))
          (by rw [sum_cons] at n ⊢;omega)
          (by rw [sum_cons] at p ⊢;omega)
          (by rw [card_cons,card_cons] at aq ⊢;omega)
        rcases _a6 (d:=d - 2) (f:=f - 2) (by rw [card_cons,card_cons] at aq;omega) (by omega) a1 with
          ⟨x,y,z,_,ao,c6,c7,bk,bl,_,_⟩
        have cl:d - 2+2=d:=by rw [sum_cons] at n;omega
        have bd:f - 2+2=f:=by rw [card_cons,card_cons] at aq;omega
        rw [show w - 2+2=w by omega] at bk
        rw [show v - 2+2=v by omega] at bl
        exact _S cl bd ⟨x,y,z,ao,c6,c7,bk,bl⟩
      ·
        have b4:∀ (X Y:Multiset ℕ),2≤ X.card→2≤ Y.card →
            (∀ x ∈ X,1≤ x)→(∀ y ∈ Y,1≤ y∧y≤2)→ X.sum=d→ Y.sum=d →
            X.card+Y.card+2*(h+1)=f+1→ _aL d f X Y:=by
          intro X Y ab di b6 am b7 b2 g;have o:=_aE (fun y hy=>(am y hy).1) (fun y hy=>(am y hy).2)
          have e:Y.count 2=X.card+(d - f)+2*h+1:=by clear * - o b2 al g;omega
          by_cases h5:∃ w ∈ X,5≤ w
          · rcases h5 with ⟨w,an,hw5⟩;obtain ⟨Xr,rfl⟩:=exists_cons_of_mem an
            have cq:2≤ Y.count 2:=by clear * - e ab a0;omega
            rcases _r (m:=Y) (v:=2) (k:=2) cq with ⟨Y',i⟩
            have a:Y'.card+2=Y.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
            have ai:Y'.sum+4=d:=by have:=congrArg Multiset.sum i;rw [b2] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
            have a1:=ih (d:=d - 4) (f:=f - 4) (b:=(w - 4)::ₘXr) (c:=Y')
              a0 (by clear * - g ab a e o a0;omega)
              (by clear * - al g ab a e o a0;omega)
              (by simp) (card_pos.mp (by clear * - a e o ab a0;omega))
              (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>b6 x (mem_cons_of_mem ag)))
              (fun y hy=>(am y (i ▸ mem_add.mpr (Or.inr hy))).1)
              (by rw [sum_cons] at b7 ⊢;omega) (by omega)
              (by rw [card_cons] at g ⊢;clear * - g a;omega)
            rcases _bg with ⟨ca,cb,cc,ap,t,a4,a5,a6,a7,a8⟩
            have bx:=_ac (d:=d - 4) (f:=f - 4)
              (by clear * - g ab a e o a0;omega)
              (by clear * - al g ab a e o a0;omega) a1 ap t a4 a5 a6 a7 a8
            have ad:=_S (d':=d) (f':=f) (by omega) (by clear * - g ab a e o a0;omega) bx
            have bz:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl
            rw [show w - 4+4=w by omega,add_zero,add_comm Y',← bz,← i] at ad
            exact ad
          · push Not at h5
            have c0:∀ x ∈ X,x≤4:=fun x hx=>by have:=h5 x hx;omega
            have af:=_bf b6 c0
            have cx:2*X.count 4+X.count 3=X.count 1+2*(d - f)+4*h+2+Y.count 1:=by clear * - af b7 o b2 e;omega
            by_cases ak:3≤ X.count 3
            · rcases _r (m:=X) (v:=3) (k:=3) ak with ⟨Xr,q⟩
              have de:4≤ Y.count 2:=by clear * - e ab a0;omega
              rcases _r (m:=Y) (v:=2) (k:=4) de with ⟨Y',i⟩
              have a2:Xr.card+3=X.card:=by have:=congrArg Multiset.card q;simp only [card_add,card_replicate] at this;omega
              have az:Xr.sum+9=d:=by have:=congrArg Multiset.sum q;rw [b7] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
              have a:Y'.card+4=Y.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
              have ai:Y'.sum+8=d:=by have:=congrArg Multiset.sum i;rw [b2] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
              have a1:=ih (d:=d - 8) (f:=f - 8) (b:=1::ₘXr) (c:=Y')
                a0 (by clear * - g af ak o e a0;omega)
                (by clear * - al g af ak o e a0;omega)
                (by simp) (card_pos.mp (by clear * - a e o af ak a0;omega))
                (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>b6 x (q ▸ mem_add.mpr (Or.inr ag))))
                (fun y hy=>(am y (i ▸ mem_add.mpr (Or.inr hy))).1)
                (by rw [sum_cons];omega) (by omega)
                (by rw [card_cons];clear * - g a2 a;omega)
              rcases _c2 with ⟨ca,cb,cc,ap,t,a4,a5,a6,a7,a8⟩
              have bx:=_ac (d:=d - 8) (f:=f - 8)
                (by clear * - g af ak o e a0;omega)
                (by clear * - al g af ak o e a0;omega) a1 ap t a4 a5 a6 a7 a8
              have ad:=_S (d':=d) (f':=f) (by omega) (by clear * - g af ak o e a0;omega) bx
              have c1:Multiset.replicate 3 3=(3::ₘ({3,3}:Multiset ℕ)):=rfl;have c2:Multiset.replicate 4 2=({2,2,2,2}:Multiset ℕ):=rfl
              rw [show (1+2)::ₘ(Xr+{3,3})=X by rw [q,c1];simp only [← singleton_add];abel,
                show Y'+{2,2,2,2}=Y by rw [add_comm,← c2,← i]] at ad
              exact ad
            · have df:2≤ X.count 4:=by clear * - cx ak a0;omega
              rcases _r (m:=X) (v:=4) (k:=2) df with ⟨Xr,q⟩
              have dg:3≤ Y.count 2:=by clear * - e ab a0;omega
              rcases _r (m:=Y) (v:=2) (k:=3) dg with ⟨Y',i⟩
              have a2:Xr.card+2=X.card:=by have:=congrArg Multiset.card q;simp only [card_add,card_replicate] at this;omega
              have az:Xr.sum+8=d:=by have:=congrArg Multiset.sum q;rw [b7] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
              have a:Y'.card+3=Y.card:=by have:=congrArg Multiset.card i;simp only [card_add,card_replicate] at this;omega
              have ai:Y'.sum+6=d:=by have:=congrArg Multiset.sum i;rw [b2] at this;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
              have a1:=ih (d:=d - 6) (f:=f - 6) (b:=2::ₘXr) (c:=Y')
                a0 (by clear * - g ab o e a0;omega)
                (by clear * - al g ab o e a0;omega)
                (by simp) (card_pos.mp (by clear * - a e o ab a0;omega))
                (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun ag=>b6 x (q ▸ mem_add.mpr (Or.inr ag))))
                (fun y hy=>(am y (i ▸ mem_add.mpr (Or.inr hy))).1)
                (by rw [sum_cons];omega) (by omega)
                (by rw [card_cons];clear * - g a2 a;omega)
              rcases _c1 with ⟨ca,cb,cc,ap,t,a4,a5,a6,a7,a8⟩
              have bx:=_ac (d:=d - 6) (f:=f - 6)
                (by clear * - g ab o e a0;omega)
                (by clear * - al g ab o e a0;omega) a1 ap t a4 a5 a6 a7 a8
              have ad:=_S (d':=d) (f':=f) (by omega) (by clear * - g ab o e a0;omega) bx
              have b0:Multiset.replicate 2 4=(4::ₘ({4}:Multiset ℕ)):=rfl;have b1:Multiset.replicate 3 2=({2,2,2}:Multiset ℕ):=rfl
              rw [show (2+2)::ₘ(Xr+{4})=X by rw [q,b0];simp only [← singleton_add];abel,
                show Y'+{2,2,2}=Y by rw [add_comm,← b1,← i]] at ad
              exact ad
        by_cases a3:∀ y ∈ c,y≤2
        · exact b4 b c cd ce r (fun y hy=>⟨s y hy,a3 y hy⟩) n p aq
        · have ae:∀ x ∈ b,x≤2:=by
            intro x hx;by_contra hgt;apply a3;intro y hy;by_contra hgt2
            exact aa ⟨⟨x,hx,by omega⟩,⟨y,hy,by omega⟩⟩
          exact _bj (b4 c b ce cd s (fun x hx=>⟨r x hx,ae x hx⟩) p n (by omega))
private lemma _b6 {d h w0 v0:ℕ} {X Y:Multiset ℕ} (a1:2≤ h) (al:2≤ w0) (am:w0+v0=5) (a9:∀ x ∈ X,3≤ x) (aa:∀ y ∈ Y,y=2) (r:w0+X.sum=d) (ab:v0+Y.sum=d) (s:X.card+Y.card+2*h+1=d) (ihXY:∀ {d' h':ℕ} {X' Y':Multiset ℕ},d'< d→1≤ h'→(∀ x ∈ X',1≤ x)→(∀ y ∈ Y',1≤ y)→ w0+X'.sum=d'→ v0+Y'.sum=d'→(w0::ₘX').card+(v0::ₘY').card+2*h'=d'+1→ _J d' d' (w0::ₘX') (v0::ₘY') w0 v0):_J d d (w0::ₘX) (v0::ₘY) w0 v0:=by
 have a2:Y.sum=2*Y.card:=by rw [_h aa];simp [mul_comm]
 have t:Y.card=X.card+2*h+1 - v0:=by clear * - ab a2 s;omega
 have z:Y.count 2=Y.card:=by
   conv_lhs=>rw [_h aa]
   exact count_replicate_self 2 Y.card
 by_cases h5:∃ w' ∈ X,5≤ w'
 · rcases h5 with ⟨w',ah,a4⟩;obtain ⟨Xr,rfl⟩:=exists_cons_of_mem ah
   have ar:2≤ Y.count 2:=by rw [card_cons] at t;clear * - t z a1 al am;omega
   rcases _r (m:=Y) (v:=2) (k:=2) ar with ⟨Y',b⟩
   have e:Y'.card+2=Y.card:=by have:=congrArg Multiset.card b;simp only [card_add,card_replicate] at this;omega
   have g:Y'.sum+4=Y.sum:=by have:=congrArg Multiset.sum b;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
   have u:=ihXY (d':=d - 4) (h':=h - 1) (X':=(w' - 4)::ₘXr) (Y':=Y')
     (by rw [sum_cons] at r;clear * - r a4;omega) (by clear * - a1;omega)
     (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>by have:=a9 x (mem_cons_of_mem hx');omega))
     (fun y hy=>by have:=aa y (b ▸ mem_add.mpr (Or.inr hy));omega)
     (by rw [sum_cons] at r ⊢;clear * - r a4;omega) (by clear * - ab g;omega)
     (by simp only [card_cons] at s ⊢;clear * - s e a1;omega)
   rcases _bg with ⟨ai,aj,ak,a5,i,l,n,o,p,q⟩
   have ac:=_aC (d:=d - 4) (f:=d - 4)
     (by rw [sum_cons] at r;clear * - r a4 al;omega) le_rfl
     u a5 i l n o p q
   have w:=_u (d':=d) (f':=d)
     (by rw [sum_cons] at r;clear * - r a4;omega)
     (by rw [sum_cons] at r;clear * - r a4;omega) ac
   have ad:Multiset.replicate 2 2=({2,2}:Multiset ℕ):=rfl
   rw [show w' - 4+4=w' by omega,add_zero,
     show (v0::ₘY')+{2,2}=v0::ₘY by rw [cons_add,add_comm Y',← ad,← b]] at w
   exact w
 · push Not at h5
   have ae:∀ x ∈ X,x≤4:=fun x hx=>by have:=h5 x hx;omega
   have a8:=_bv (fun x hx=>by have:=a9 x hx;omega) ae
   have an:X.count 2=0:=count_eq_zero.mpr (fun hm=>by have:=a9 2 hm;omega)
   have ao:2*X.count 4+X.count 3=4*h - 3:=by clear * - a8 an r ab a2 s am a1;omega
   by_cases a0:3≤ X.count 3
   · rcases _r (m:=X) (v:=3) (k:=3) a0 with ⟨Xr,c⟩
     have ap:3≤ X.card:=by clear * - a8 a0;omega
     have as:4≤ Y.count 2:=by clear * - t z ap a1 al am;omega
     rcases _r (m:=Y) (v:=2) (k:=4) as with ⟨Y',b⟩
     have j:Xr.card+3=X.card:=by have:=congrArg Multiset.card c;simp only [card_add,card_replicate] at this;omega
     have a:Xr.sum+9=X.sum:=by have:=congrArg Multiset.sum c;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     have e:Y'.card+4=Y.card:=by have:=congrArg Multiset.card b;simp only [card_add,card_replicate] at this;omega
     have g:Y'.sum+8=Y.sum:=by have:=congrArg Multiset.sum b;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     have u:=ihXY (d':=d - 8) (h':=h - 1) (X':=1::ₘXr) (Y':=Y')
      (by clear * - r a;omega) (by clear * - a1;omega)
      (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>by have:=a9 x (c ▸ mem_add.mpr (Or.inr hx'));omega))
      (fun y hy=>by have:=aa y (b ▸ mem_add.mpr (Or.inr hy));omega)
      (by rw [sum_cons];clear * - r a;omega) (by clear * - ab g;omega)
      (by simp only [card_cons];clear * - s j e a1;omega)
     rcases _c2 with ⟨ai,aj,ak,a5,i,l,n,o,p,q⟩
     have ac:=_aC (d:=d - 8) (f:=d - 8)
      (by clear * - r a;omega) le_rfl u a5 i l n o p q
     have w:=_u (d':=d) (f':=d)
      (by clear * - r a;omega) (by clear * - r a;omega) ac
     have af:Multiset.replicate 3 3=(3::ₘ({3,3}:Multiset ℕ)):=rfl;have ag:Multiset.replicate 4 2=({2,2,2,2}:Multiset ℕ):=rfl
     rw [show (1+2)::ₘ(Xr+{3,3})=X by rw [c,af];simp only [← singleton_add];abel,
      show (v0::ₘY')+{2,2,2,2}=v0::ₘY by rw [cons_add,add_comm Y',← ag,← b]] at w
     exact w
   · have a3:2≤ X.count 4:=by clear * - ao a0 a1;omega
     rcases _r (m:=X) (v:=4) (k:=2) a3 with ⟨Xr,c⟩
     have aq:2≤ X.card:=by clear * - a8 a3;omega
     have au:3≤ Y.count 2:=by clear * - t z aq a1 al am;omega
     rcases _r (m:=Y) (v:=2) (k:=3) au with ⟨Y',b⟩
     have j:Xr.card+2=X.card:=by have:=congrArg Multiset.card c;simp only [card_add,card_replicate] at this;omega
     have a:Xr.sum+8=X.sum:=by have:=congrArg Multiset.sum c;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     have e:Y'.card+3=Y.card:=by have:=congrArg Multiset.card b;simp only [card_add,card_replicate] at this;omega
     have g:Y'.sum+6=Y.sum:=by have:=congrArg Multiset.sum b;simp only [sum_add,sum_replicate,smul_eq_mul] at this;omega
     have u:=ihXY (d':=d - 6) (h':=h - 1) (X':=2::ₘXr) (Y':=Y')
      (by clear * - r a;omega) (by clear * - a1;omega)
      (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>by have:=a9 x (c ▸ mem_add.mpr (Or.inr hx'));omega))
      (fun y hy=>by have:=aa y (b ▸ mem_add.mpr (Or.inr hy));omega)
      (by rw [sum_cons];clear * - r a;omega) (by clear * - ab g;omega)
      (by simp only [card_cons];clear * - s j e a1;omega)
     rcases _c1 with ⟨ai,aj,ak,a5,i,l,n,o,p,q⟩
     have ac:=_aC (d:=d - 6) (f:=d - 6)
      (by clear * - r a;omega) le_rfl u a5 i l n o p q
     have w:=_u (d':=d) (f':=d)
      (by clear * - r a;omega) (by clear * - r a;omega) ac
     have a6:Multiset.replicate 2 4=(4::ₘ({4}:Multiset ℕ)):=rfl;have a7:Multiset.replicate 3 2=({2,2,2}:Multiset ℕ):=rfl
     rw [show (2+2)::ₘ(Xr+{4})=X by rw [c,a6];simp only [← singleton_add];abel,
      show (v0::ₘY')+{2,2,2}=v0::ₘY by rw [cons_add,add_comm Y',← a7,← b]] at w
     exact w
private lemma _cN:∀ (d:ℕ) {h:ℕ} {br cr:Multiset ℕ}, 1≤ h→(∀ x ∈ br,1≤ x)→(∀ y ∈ cr,1≤ y)→2+br.sum=d→3+cr.sum=d→(2::ₘbr).card+(3::ₘcr).card+2*h=d+1→ _J d d (2::ₘbr) (3::ₘcr) 2 3:=by
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih =>
  intro h br cr hh l n o p b5
  have a:br.card+cr.card+2*h+1=d:=by rw [card_cons,card_cons] at b5;omega
  by_cases z:br=0∨cr=0
  · rcases z with rfl|rfl
    · simp only [Multiset.sum_zero,add_zero] at o;simp only [Multiset.card_zero] at a;omega
    · simp only [Multiset.sum_zero,add_zero] at p
      have a8:br≠0:=by intro h0;subst h0;simp at o;omega
      have aa:1≤ br.card:=card_pos.mpr a8;simp only [Multiset.card_zero] at a;omega
  · have aa:1≤ br.card:=card_pos.mpr (fun h0=>z (Or.inl h0));have ak:1≤ cr.card:=card_pos.mpr (fun h0=>z (Or.inr h0))
    by_cases av:(∃ w' ∈ br,3≤ w')∧(∃ v' ∈ cr,3≤ v')
    · rcases av with ⟨⟨w',a0,hw'3⟩,⟨v',a1,hv'3⟩⟩;obtain ⟨br',rfl⟩:=exists_cons_of_mem a0;obtain ⟨cr',rfl⟩:=exists_cons_of_mem a1
      have e:_J (d - 2) (d - 2) (2::ₘ(w' - 2)::ₘbr') (3::ₘ(v' - 2)::ₘcr') 2 3:=by
        by_cases ai:h=1
        · subst ai
          have al:1 ∈ (w' - 2)::ₘbr'∨1 ∈ (v' - 2)::ₘcr':=by
            by_contra hno;push Not at hno
            have az:∀ x ∈ (w' - 2)::ₘbr',2≤ x:=fun x hx=>by
              have am:1≤ x :=
                (mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>l x (mem_cons_of_mem hx'))
              have ar:x≠1:=fun heq=>hno.1 (heq ▸ hx);omega
            have b0:∀ y ∈ (v' - 2)::ₘcr',2≤ y:=fun y hy=>by
              have am:1≤ y :=
                (mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>n y (mem_cons_of_mem hy'))
              have ar:y≠1:=fun heq=>hno.2 (heq ▸ hy);omega
            have as:=_e az;have au:=_e b0;rw [sum_cons] at o p as au;simp only [card_cons] at a as au;omega
          have b1:=_aK (d - 2) (w:=2) (v:=3)
            (b_rem:=(w' - 2)::ₘbr') (c_rem:=(v' - 2)::ₘcr')
            (by simp only [card_cons] at a ⊢;omega) (by omega) (by omega) (by omega)
            (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>l x (mem_cons_of_mem hx')))
            (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>n y (mem_cons_of_mem hy')))
            (by rw [sum_cons] at o ⊢;omega)
            (by rw [sum_cons] at p ⊢;omega)
            (by simp only [card_cons] at a ⊢;omega) al
          exact _u rfl (by simp only [card_cons] at a ⊢;omega)
            (_aX b1)
        · exact ih (d - 2) (by omega) (h:=h - 1) (br:=(w' - 2)::ₘbr') (cr:=(v' - 2)::ₘcr')
            (by omega)
            (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>l x (mem_cons_of_mem hx')))
            (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>n y (mem_cons_of_mem hy')))
            (by rw [sum_cons] at o ⊢;omega)
            (by rw [sum_cons] at p ⊢;omega)
            (by simp only [card_cons] at a ⊢;omega)
      have hl:=_ai 0 (d:=d - 2) (f:=d - 2) (by omega) le_rfl e
      have ab:=_u (d':=d) (f':=d) (by omega) (by omega) hl
      rwa [show w' - 2+2+0=w' by omega,show v' - 2+2+0=v' by omega] at ab
    · by_cases aw:1 ∈ br
      · obtain ⟨br',rfl⟩:=exists_cons_of_mem aw
        have b2:∃ v' ∈ cr,2≤ v':=by
          by_contra hno;push Not at hno
          have aj:∀ y ∈ cr,y=1:=fun y hy=>by have:=n y hy;have:=hno y hy;omega
          have hcs1:cr.sum=cr.card:=by rw [_h aj];simp
          rw [card_cons] at a;omega
        rcases b2 with ⟨v',a1,hv'2⟩;obtain ⟨cr',rfl⟩:=exists_cons_of_mem a1
        have e:=ih (d - 1) (by omega) (h:=h) (br:=br') (cr:=(v' - 1)::ₘcr') hh
          (fun x hx=>l x (mem_cons_of_mem hx))
          (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>n y (mem_cons_of_mem hy')))
          (by rw [sum_cons] at o;omega)
          (by rw [sum_cons] at p ⊢;omega)
          (by simp only [card_cons] at a ⊢;omega)
        have hl:=_ar (d:=d - 1) (f:=d - 1) (by omega) le_rfl e
        have ab:=_u (d':=d) (f':=d) (by omega) (by omega) hl
        rwa [show v' - 1+1=v' by omega] at ab
      · by_cases aj:1 ∈ cr
        · obtain ⟨cr',rfl⟩:=exists_cons_of_mem aj
          have b3:∃ w' ∈ br,2≤ w':=by
            by_contra hno;push Not at hno
            have an:∀ x ∈ br,x=1:=fun x hx=>by have:=l x hx;have:=hno x hx;omega
            have hbs1:br.sum=br.card:=by rw [_h an];simp
            rw [card_cons] at a;omega
          rcases b3 with ⟨w',a0,hw'2⟩;obtain ⟨br',rfl⟩:=exists_cons_of_mem a0
          have e:=ih (d - 1) (by omega) (h:=h) (br:=(w' - 1)::ₘbr') (cr:=cr') hh
            (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>l x (mem_cons_of_mem hx')))
            (fun y hy=>n y (mem_cons_of_mem hy))
            (by rw [sum_cons] at o ⊢;omega)
            (by rw [sum_cons] at p;omega)
            (by simp only [card_cons] at a ⊢;omega)
          have hl:=_W (_ar (d:=d - 1) (f:=d - 1) (by omega) le_rfl (_W e))
          have ab:=_u (d':=d) (f':=d) (by omega) (by omega) hl
          rwa [show w' - 1+1=w' by omega] at ab
        · have a9:∀ x ∈ br,2≤ x:=fun x hx=>by
            have:=l x hx;have hn:x≠1:=fun heq=>aw (heq ▸ hx);omega
          have ac:∀ y ∈ cr,2≤ y:=fun y hy=>by
            have:=n y hy;have hn:y≠1:=fun heq=>aj (heq ▸ hy);omega
          by_cases c:∀ y ∈ cr,y=2
          · by_cases ax:2 ∈ br
            · obtain ⟨br',rfl⟩:=exists_cons_of_mem ax
              have a3:2≤ cr.card:=by
                by_contra hlt
                have ad:cr.card=1:=by omega
                have i:cr.sum=2:=by rw [_h c,ad];rfl
                have ae:d=5:=by omega
                rw [sum_cons] at o
                have a4:br'≠0:=by intro h0;subst h0;simp at o;omega
                rcases exists_mem_of_ne_zero a4 with ⟨x,hx⟩;have hx2:=a9 x (mem_cons_of_mem hx);have hxle:=le_sum_of_mem hx;omega
              have a5:2≤ cr.count 2:=by rw [_h c,count_replicate_self];exact a3
              rcases _r (m:=cr) (v:=2) (k:=2) a5 with ⟨cr'',a2⟩;have q:Multiset.replicate 2 2=(2::ₘ2::ₘ(0:Multiset ℕ)):=rfl;rw [q,cons_add,cons_add,zero_add] at a2;subst a2
              have e:=ih (d - 2) (by omega) (h:=h) (br:=br') (cr:=2::ₘcr'') hh
                (fun x hx=>l x (mem_cons_of_mem hx))
                (fun y hy=>n y (mem_cons_of_mem hy))
                (by rw [sum_cons] at o;omega)
                (by rw [sum_cons] at p;omega)
                (by simp only [card_cons] at a ⊢;omega)
              exact _u (by omega) (by omega) (_aY e)
            · have af:∀ x ∈ br,3≤ x:=fun x hx=>by
                have:=a9 x hx;have hn:x≠2:=fun heq=>ax (heq ▸ hx);omega
              by_cases ai:h=1
              · subst ai
                have i:cr.sum=2*cr.card:=by rw [_h c];simp [mul_comm]
                have r:=_e af
                have s:br.card=1:=by clear * - r o p i a aa;omega
                have g:cr.card=1:=by clear * - r o p i a s;omega
                have ae:d=5:=by clear * - p i g;omega
                rcases card_eq_one.mp s with ⟨x,rfl⟩;rcases card_eq_one.mp g with ⟨y,rfl⟩
                have ao:x=3:=by simp [ae] at o;omega
                have b4:y=2:=by simp [ae] at p;omega
                subst ao;subst b4;exact _u ae.symm ae.symm _cO
              · exact _b6 (w0:=2) (v0:=3) (by omega) (by omega) (by omega) af c o p a
                 (fun hlt hh' hXp hYp hXs' hYs' a=>ih _ hlt hh' hXp hYp hXs' hYs' a)
          ·
            have b:∀ x ∈ br,x=2:=by
              intro x hx;by_contra ar
              have ao:3≤ x:=by have:=a9 x hx;omega
              apply c;intro y hy;by_contra hne2
              have ap:3≤ y:=by have:=ac y hy;omega
              exact av ⟨⟨x,hx,ao⟩,⟨y,hy,ap⟩⟩
            by_cases ay:2 ∈ cr
            · obtain ⟨cr',rfl⟩:=exists_cons_of_mem ay
              have a6:2≤ br.card:=by
                by_contra hlt
                have ag:br.card=1:=by omega
                have j:br.sum=2:=by rw [_h b,ag];rfl
                have hd4:d=4:=by omega
                rw [sum_cons] at p;omega
              have a7:2≤ br.count 2:=by rw [_h b,count_replicate_self];exact a6
              rcases _r (m:=br) (v:=2) (k:=2) a7 with ⟨br'',hbr_eq⟩;have q:Multiset.replicate 2 2=(2::ₘ2::ₘ(0:Multiset ℕ)):=rfl;rw [q,cons_add,cons_add,zero_add] at hbr_eq;subst hbr_eq
              have e:=ih (d - 2) (by omega) (h:=h) (br:=2::ₘbr'') (cr:=cr') hh
                (fun x hx=>l x (mem_cons_of_mem hx))
                (fun y hy=>n y (mem_cons_of_mem hy))
                (by rw [sum_cons] at o;omega)
                (by rw [sum_cons] at p;omega)
                (by simp only [card_cons] at a ⊢;omega)
              exact _u (by omega) (by omega)
                (_W (_aY (_W e)))
            · have ah:∀ y ∈ cr,3≤ y:=fun y hy=>by
                have:=ac y hy;have hn:y≠2:=fun heq=>ay (heq ▸ hy);omega
              by_cases ai:h=1
              · subst ai
                have j:br.sum=2*br.card:=by rw [_h b];simp [mul_comm]
                have t:=_e ah
                have g:cr.card=1:=by clear * - t o p j a ak;omega
                have u:br.card=2:=by clear * - t o p j a g;omega
                have aq:d=6:=by clear * - o j u;omega
                rcases card_eq_one.mp g with ⟨y,rfl⟩
                have ap:y=3:=by simp [aq] at p;omega
                subst ap
                have hbr_eq:br={2,2}:=by rw [_h b,u];rfl
                subst hbr_eq;exact _u aq.symm aq.symm _ci
              · exact _W (_b6 (d:=d) (h:=h) (w0:=3) (v0:=2) (by omega) (by omega) (by omega) ah b p o
                 (by omega) (fun hlt hh' hXp hYp hXs' hYs' a =>
                  _W (ih _ hlt hh' hYp hXp hYs' hXs' (by omega))))
private lemma _cW:∀ (d:ℕ) {h f:ℕ} {br cr:Multiset ℕ}, 1≤ h→2≤ f→ f≤ d→(∀ x ∈ br,1≤ x)→(∀ y ∈ cr,1≤ y)→2+br.sum=d→2+cr.sum=d→(2::ₘbr).card+(2::ₘcr).card+2*h=f+1→ _J d f (2::ₘbr) (2::ₘcr) 2 2:=by
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih =>
  intro h f br cr hh hf2 hfd a1 a2 a9 aa b6
  have e:br.card+cr.card+2*h+1=f:=by rw [card_cons,card_cons] at b6;omega
  by_cases m:br=0∨cr=0
  · rcases m with rfl|rfl
    · simp at a9;omega
    · simp at aa;omega
  · have z:1≤ br.card:=card_pos.mpr (fun h0=>m (Or.inl h0));have a0:1≤ cr.card:=card_pos.mpr (fun h0=>m (Or.inr h0))
    by_cases ax:f=d∧(2 ∈ cr∨2 ∈ br)
    · rcases ax with ⟨av,h2c|h2b⟩
      · obtain ⟨cr',rfl⟩:=exists_cons_of_mem h2c
        have n:=_ae h (d:=d - 2) (f:=d - 2) (b:=br) (c:=2::ₘcr')
          hh (by omega) le_rfl (fun h0=>m (Or.inl h0)) (by simp)
          a1 a2 (by omega) (by omega) (by omega)
        exact _u (by omega) (by omega) (_al n)
      · obtain ⟨br',rfl⟩:=exists_cons_of_mem h2b
        have n:=_ae h (d:=d - 2) (f:=d - 2) (b:=cr) (c:=2::ₘbr')
          hh (by omega) le_rfl (fun h0=>m (Or.inr h0)) (by simp)
          a2 a1 (by omega) (by omega) (by omega)
        exact _u (by omega) (by omega) (_W (_al n))
    · by_cases ay:1 ∈ br
      · obtain ⟨br',rfl⟩:=exists_cons_of_mem ay
        have b0:∃ v' ∈ cr,2≤ v':=by
          by_contra hno;push Not at hno
          have al:∀ y ∈ cr,y=1:=fun y hy=>by have:=a2 y hy;have:=hno y hy;omega
          have hcs1:cr.sum=cr.card:=by rw [_h al];simp
          rw [card_cons] at e;omega
        rcases b0 with ⟨v',ak,hv'2⟩;obtain ⟨cr',rfl⟩:=exists_cons_of_mem ak
        have g:=ih (d - 1) (by omega) (h:=h) (f:=f - 1) (br:=br') (cr:=(v' - 1)::ₘcr')
          hh (by rw [card_cons,card_cons] at e;omega) (by omega)
          (fun x hx=>a1 x (mem_cons_of_mem hx))
          (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>a2 y (mem_cons_of_mem hy')))
          (by rw [sum_cons] at a9;omega)
          (by rw [sum_cons] at aa ⊢;omega)
          (by simp only [card_cons] at e ⊢;omega)
        have hl:=_ar (d:=d - 1) (f:=f - 1)
          (by rw [card_cons,card_cons] at e;omega) (by omega) g
        have a8:=_u (d':=d) (f':=f) (by omega) (by omega) hl
        rwa [show v' - 1+1=v' by omega] at a8
      · by_cases al:1 ∈ cr
        · obtain ⟨cr',rfl⟩:=exists_cons_of_mem al
          have b1:∃ w' ∈ br,2≤ w':=by
            by_contra hno;push Not at hno
            have an:∀ x ∈ br,x=1:=fun x hx=>by have:=a1 x hx;have:=hno x hx;omega
            have hbs1:br.sum=br.card:=by rw [_h an];simp
            rw [card_cons] at e;omega
          rcases b1 with ⟨w',a7,hw'2⟩;obtain ⟨br',rfl⟩:=exists_cons_of_mem a7
          have g:=ih (d - 1) (by omega) (h:=h) (f:=f - 1) (br:=(w' - 1)::ₘbr') (cr:=cr')
            hh (by rw [card_cons,card_cons] at e;omega) (by omega)
            (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>a1 x (mem_cons_of_mem hx')))
            (fun y hy=>a2 y (mem_cons_of_mem hy))
            (by rw [sum_cons] at a9 ⊢;omega)
            (by rw [sum_cons] at aa;omega)
            (by simp only [card_cons] at e ⊢;omega)
          have hl:=_W (_ar (d:=d - 1) (f:=f - 1)
            (by rw [card_cons,card_cons] at e;omega) (by omega) (_W g))
          have a8:=_u (d':=d) (f':=f) (by omega) (by omega) hl
          rwa [show w' - 1+1=w' by omega] at a8
        · have a3:∀ x ∈ br,2≤ x:=fun x hx=>by
            have:=a1 x hx;have hn:x≠1:=fun heq=>ay (heq ▸ hx);omega
          have a4:∀ y ∈ cr,2≤ y:=fun y hy=>by
            have:=a2 y hy;have hn:y≠1:=fun heq=>al (heq ▸ hy);omega
          by_cases a6:2 ∈ cr∨2 ∈ br
          · have hs1:f< d:=by by_contra hge;exact ax ⟨by omega,a6⟩
            have j:∀ (X Y:Multiset ℕ),1≤ X.card→1≤ Y.card →
                (∀ x ∈ X,2≤ x)→(∀ y ∈ Y,2≤ y) →
                2+X.sum=d→2+Y.sum=d →
                X.card+Y.card+2*h+1=f→(∃ w' ∈ X,3≤ w')→2 ∈ Y →
                _J d f (2::ₘX) (2::ₘY) 2 2:=by
              intro X Y b7 b8 b9 ba am ah a bb bc;rcases bb with ⟨w',a7,hw'3⟩;obtain ⟨Xr,rfl⟩:=exists_cons_of_mem a7;obtain ⟨Yr,rfl⟩:=exists_cons_of_mem bc
              have g:_J (d - 2) (f - 1) (2::ₘ(w' - 2)::ₘXr) (2::ₘYr) 2 2:=by
                by_cases as:Yr=0
                · subst as;simp at ah;omega
                · exact ih (d - 2) (by omega) (h:=h) (f:=f - 1) (br:=(w' - 2)::ₘXr) (cr:=Yr)
                   hh (by rw [card_cons,card_cons] at a;omega) (by omega)
                   (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>by have:=b9 x (mem_cons_of_mem hx');omega))
                   (fun y hy=>by have:=ba y (mem_cons_of_mem hy);omega)
                   (by rw [sum_cons] at am ⊢;omega)
                   (by rw [sum_cons] at ah;omega)
                   (by simp only [card_cons] at a ⊢;omega)
              have hl:=_bH (d:=d - 2) (f:=f - 1)
                (by rw [card_cons,card_cons] at a;omega) (by omega) g
              have a8:=_u (d':=d) (f':=f) (by omega) (by omega) hl
              rwa [show w' - 2+2=w' by omega] at a8
            have ad:((∃ w' ∈ br,3≤ w')∧2 ∈ cr)∨((∃ v' ∈ cr,3≤ v')∧2 ∈ br):=by
              have i:¬ ((∀ x ∈ br,x=2)∧(∀ y ∈ cr,y=2)):=by
                rintro ⟨h1,h2⟩
                have hbs2:br.sum=2*br.card:=by rw [_h h1];simp [mul_comm]
                have hcs2:cr.sum=2*cr.card:=by rw [_h h2];simp [mul_comm]
                omega
              rcases a6 with h2c|h2b
              · by_cases h3b:∃ w' ∈ br,3≤ w'
                · exact Or.inl ⟨h3b,h2c⟩
                · push Not at h3b
                  have k:∀ x ∈ br,x=2:=fun x hx=>by have:=a3 x hx;have:=h3b x hx;omega
                  have h2b:2 ∈ br:=by rcases exists_mem_of_ne_zero (card_pos.mp z) with ⟨x,hx⟩;exact k x hx ▸ hx
                  have ab:∃ v' ∈ cr,3≤ v':=by
                   by_contra hno;push Not at hno
                   exact i ⟨k,fun y hy=>by have:=a4 y hy;have:=hno y hy;omega⟩
                  exact Or.inr ⟨ab,h2b⟩
              · by_cases ab:∃ v' ∈ cr,3≤ v'
                · exact Or.inr ⟨ab,h2b⟩
                · push Not at ab
                  have l:∀ y ∈ cr,y=2:=fun y hy=>by have:=a4 y hy;have:=ab y hy;omega
                  have h2c:2 ∈ cr:=by rcases exists_mem_of_ne_zero (card_pos.mp a0) with ⟨y,hy⟩;exact l y hy ▸ hy
                  have h3b:∃ w' ∈ br,3≤ w':=by
                   by_contra hno;push Not at hno
                   exact i ⟨fun x hx=>by have:=a3 x hx;have:=hno x hx;omega,l⟩
                  exact Or.inl ⟨h3b,h2c⟩
            rcases ad with ⟨h3b,h2c⟩|⟨ab,h2b⟩
            · exact j br cr z a0 a3 a4 a9 aa e h3b h2c
            · exact _W (j cr br a0 z a4 a3 aa a9 (by omega) ab h2b)
          · push Not at a6
            have ae:∀ x ∈ br,3≤ x:=fun x hx=>by
              have:=a3 x hx;have hn:x≠2:=fun heq=>a6.2 (heq ▸ hx);omega
            have af:∀ y ∈ cr,3≤ y:=fun y hy=>by
              have:=a4 y hy;have hn:y≠2:=fun heq=>a6.1 (heq ▸ hy);omega
            rcases _aH (card_pos.mp z) with ⟨mb,q,r⟩;rcases _aH (card_pos.mp a0) with ⟨mc,s,u⟩;have ao:3≤ mb:=ae mb q;have ap:3≤ mc:=af mc s
            by_cases hh2:2≤ h
            · obtain ⟨br',rfl⟩:=exists_cons_of_mem q;obtain ⟨cr',rfl⟩:=exists_cons_of_mem s
              have g:=ih (d - 2) (by omega) (h:=h - 1) (f:=f - 2)
                (br:=(mb - 2)::ₘbr') (cr:=(mc - 2)::ₘcr')
                (by omega) (by rw [card_cons,card_cons] at e;omega) (by omega)
                (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>by have:=ae x (mem_cons_of_mem hx');omega))
                (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>by have:=af y (mem_cons_of_mem hy');omega))
                (by rw [sum_cons] at a9 ⊢;omega)
                (by rw [sum_cons] at aa ⊢;omega)
                (by simp only [card_cons] at e ⊢;omega)
              have hl:=_ai 0 (d:=d - 2) (f:=f - 2)
                (by rw [card_cons,card_cons] at e;omega) (by omega) g
              have a8:=_u (d':=d) (f':=f) (by omega) (by omega) hl
              rwa [show mb - 2+2+0=mb by omega,show mc - 2+2+0=mc by omega] at a8
            ·
              have b2:h=1:=by omega
              subst b2
              have a5:∀ (X Y:Multiset ℕ) (m1 m2:ℕ),
                  1≤ X.card→1≤ Y.card→ m1 ∈ X→ m2 ∈ Y →
                  (∀ x ∈ X,m1≤ x)→(∀ y ∈ Y,m2≤ y) →
                  3≤ m1→ m1≤ m2→2+X.sum=d→2+Y.sum=d →
                  X.card+Y.card+3=f→ _J d f (2::ₘX) (2::ₘY) 2 2:=by
                intro X Y m1 m2 b7 b8 ai aj o p az au am ah a;obtain ⟨Xr,rfl⟩:=exists_cons_of_mem ai;obtain ⟨Yr,rfl⟩:=exists_cons_of_mem aj;set t:=m1 - 3;have aq:=_e o;have ar:=_e (fun y hy=>au.trans (p y hy))
                have aw:t≤ d - f:=by
                  have b3:2≤(m1::ₘXr).card+(m2::ₘYr).card:=by omega
                  have ac:m1=t+3:=by omega
                  have hle2:2*(t+f)≤2*d:=by nlinarith only [aq,ar,am,ah,a,b3,ac]
                  omega
                have b4:=_aK (d - 2 - t) (w:=2) (v:=2)
                  (b_rem:=1::ₘXr) (c_rem:=(m2 - m1+1)::ₘYr)
                  (by simp only [card_cons] at a ⊢;omega) (by omega) (by omega) (by omega)
                  (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>by have:=o x (mem_cons_of_mem hx');omega))
                  (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>by have:=p y (mem_cons_of_mem hy');omega))
                  (by rw [sum_cons] at am ⊢;omega)
                  (by rw [sum_cons] at ah ⊢;omega)
                  (by simp only [card_cons] at a ⊢;omega)
                  (Or.inl (mem_cons_self 1 Xr))
                have b5:_J (d - 2 - t) (f - 2) (2::ₘ1::ₘXr) (2::ₘ(m2 - m1+1)::ₘYr) 2 2 :=
                  _u rfl (by simp only [card_cons] at a ⊢;omega)
                   (_aX b4)
                have hl:=_ai t (d:=d - 2 - t) (f:=f - 2)
                  (by simp only [card_cons] at a;omega) (by omega) b5
                have a8:=_u (d':=d) (f':=f) (by omega) (by omega) hl
                rwa [show 1+2+t=m1 by omega,show m2 - m1+1+2+t=m2 by omega] at a8
              by_cases ag:mb≤ mc
              · exact a5 br cr mb mc z a0 q s r u ao ag a9 aa e
              · exact _W (a5 cr br mc mb a0 z s q u r ap
                  (by omega) aa a9 (by omega))
private lemma _bb {d h f w v:ℕ} {br cr:Multiset ℕ} (hh:1≤ h) (ap:2≤ f) (aq:f≤ d) (b9:1≤ w) (ba:1≤ v) (hwv3:3≤ w+v) (e:∀ x ∈ br,1≤ x) (g:∀ y ∈ cr,1≤ y) (aa:w+br.sum=d) (ab:v+cr.sum=d) (ar:(w::ₘbr).card+(v::ₘcr).card+2*h=f+1):_J d f (w::ₘbr) (v::ₘcr) w v:=by
 have as:br.card+cr.card+2*h+1=f:=by rw [card_cons,card_cons] at ar;omega
 by_cases u:br=0∨cr=0
 · rcases u with rfl|rfl
   · have bb:w=d:=by simpa using aa
     subst bb
     exact _bq (_ae h hh ap aq (by simp) (by simp)
       (fun x hx=>by rw [mem_singleton.mp hx];exact b9)
       (fun y hy=>(mem_cons.mp hy).elim (fun h'=>by omega) (fun hy'=>g y hy'))
       (by simp) (by simpa using ab) (by exact ar))
   · have bc:v=d:=by simpa using ab
     subst bc
     exact _W (_bq (_ae h hh ap aq (by simp) (by simp)
       (fun y hy=>by rw [mem_singleton.mp hy];exact ba)
       (fun x hx=>(mem_cons.mp hx).elim (fun h'=>by omega) (fun hx'=>e x hx'))
       (by simp) (by simpa using aa) (by rw [add_comm ({v}:Multiset ℕ).card];exact ar)))
 · have p:br≠0:=fun h0=>u (Or.inl h0);have q:cr≠0:=fun h0=>u (Or.inr h0);have ac:1≤ br.card:=card_pos.mpr p;have ad:1≤ cr.card:=card_pos.mpr q
   by_cases a8:w=1
   · subst a8
     have a:=_ae h (d:=d - 1) (f:=f - 1) (b:=br) (c:=(v - 1)::ₘcr)
       hh (by omega) (by omega) p (by simp) e
       (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>g y hy'))
       (by omega) (by rw [sum_cons];omega)
       (by rw [card_cons];omega)
     have hl:=_aS (d:=d - 1) (f:=f - 1) (by omega) (by omega) a
     have a5:=_u (d':=d) (f':=f) (by omega) (by omega) hl
     rwa [show v - 1+1=v by omega] at a5
   · by_cases a9:v=1
     · subst a9
       have a:=_ae h (d:=d - 1) (f:=f - 1) (b:=cr) (c:=(w - 1)::ₘbr)
         hh (by omega) (by omega) q (by simp) g
         (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>e x hx'))
         (by omega) (by rw [sum_cons];omega)
         (by rw [card_cons];omega)
       have hl:=_W (_aS (d:=d - 1) (f:=f - 1) (by omega) (by omega) a)
       have a5:=_u (d':=d) (f':=f) (by omega) (by omega) hl
       rwa [show w - 1+1=w by omega] at a5
     · by_cases bj:3≤ w∧3≤ v
       · rcases bj with ⟨hw3,hv3⟩
         by_cases hh2:2≤ h
         · have a:=_ae (h - 1) (d:=d - 2) (f:=f - 2)
             (b:=(w - 2)::ₘbr) (c:=(v - 2)::ₘcr)
             (by omega) (by omega) (by omega) (by simp) (by simp)
             (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>e x hx'))
             (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>g y hy'))
             (by rw [sum_cons];omega) (by rw [sum_cons];omega)
             (by simp only [card_cons];omega)
           have hl:=_a6 (d:=d - 2) (f:=f - 2) (by omega) (by omega) a
           have a5:=_u (d':=d) (f':=f) (by omega) (by omega) hl
           rwa [show w - 2+2=w by omega,show v - 2+2=v by omega] at a5
         ·
           have au:h=1:=by omega
           subst au;set B1:=(w - 2)::ₘbr;set C1:=(v - 2)::ₘcr;set g1:=(B1+C1).gcd;set K:=br.card+cr.card+1
           have av:g1*K≤ d - 2→ _J d f (w::ₘbr) (v::ₘcr) w v:=fun hgd=>by
             have ae:=_L (B1.card+C1.card) (d:=d - 2) rfl
               (by simp [B1]) (by simp [C1])
               (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>e x hx'))
               (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>g y hy'))
               (by simp [B1];omega) (by simp [C1];omega)
               (by rw [show B1.card+C1.card - 1=K by simp only [B1,C1,K,card_cons];omega];exact hgd)
             have af:_aL (d - 2) (f - 2) B1 C1 :=
               _S rfl (by simp only [B1,C1,card_cons];omega) (_a5 ae)
             have hl:=_a6 (d:=d - 2) (f:=f - 2) (by omega) (by omega) af
             have a5:=_u (d':=d) (f':=f) (by omega) (by omega) hl
             rwa [show w - 2+2=w by omega,show v - 2+2=v by omega] at a5
           by_cases l:g1*K≤ d - 2
           · exact av l
           · have z:2≤ g1:=by
               by_contra hlt
               have am:0< g1:=_ao (by simp [B1]) (fun x hx=>by
                 rcases mem_add.mp hx with h|h
                 · exact (mem_cons.mp h).elim (fun h'=>by omega) (fun hx'=>e x hx')
                 · exact (mem_cons.mp h).elim (fun h'=>by omega) (fun hy'=>g x hy'))
               have:g1=1:=by omega
               rw [this,one_mul] at l;omega
             have hw4:4≤ w:=by
               have:g1≤ w - 2:=_a4 (by omega) (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self (w - 2) br))))
               omega
             have b5:4≤ v:=by
               have:g1≤ v - 2:=_a4 (by omega) (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self (v - 2) cr))))
               omega
             have bd:f+1≤ d:=by
               have be:=_e (s:=B1+C1) (m:=2) (fun x hx=>by
                 have aw:0< x:=by
                   rcases mem_add.mp hx with h|h
                   · exact (mem_cons.mp h).elim (fun h'=>by omega) (fun hx'=>e x hx')
                   · exact (mem_cons.mp h).elim (fun h'=>by omega) (fun hy'=>g x hy')
                 exact le_trans z (_a4 aw (gcd_dvd hx)))
               simp only [B1,C1,sum_add,sum_cons,card_add,card_cons] at be;omega
             set B2:=(w - 3)::ₘbr;set C2:=(v - 3)::ₘcr;set g2:=(B2+C2).gcd
             have a6:Nat.Coprime g1 g2:=by
               rw [Nat.coprime_iff_gcd_eq_one];set k:=Nat.gcd g1 g2
               have bf:k ∣ w - 2:=(Nat.gcd_dvd_left g1 g2).trans
                 (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
               have bg:k ∣ w - 3:=(Nat.gcd_dvd_right g1 g2).trans
                 (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
               have a0:k ∣ 1:=by rw [show 1=(w - 2) - (w - 3) by omega];exact Nat.dvd_sub bf bg
               exact Nat.eq_one_of_dvd_one a0
             have ax:g2*K≤ d - 3→ _J d f (w::ₘbr) (v::ₘcr) w v:=fun hgd=>by
               have ae:=_L (B2.card+C2.card) (d:=d - 3) rfl
                 (by simp [B2]) (by simp [C2])
                 (fun x hx=>(mem_cons.mp hx).elim (fun h=>by omega) (fun hx'=>e x hx'))
                 (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>g y hy'))
                 (by simp [B2];omega) (by simp [C2];omega)
                 (by rw [show B2.card+C2.card - 1=K by simp only [B2,C2,K,card_cons];omega];exact hgd)
               have af:_aL (d - 3) (f - 2) B2 C2 :=
                 _S rfl (by simp only [B2,C2,card_cons];omega) (_a5 ae)
               have h1:=_a6 (d:=d - 3) (f:=f - 2) (by omega) (by omega) af
               have h2:=_aF 1 (d:=d - 3+2) (f:=f - 2+2) (by omega) h1
               have bh:=_u (d':=d) (f':=f) (by omega) (by omega) h2
               rwa [show w - 3+2+1=w by omega,show v - 3+2+1=v by omega] at bh
             by_cases n:g2*K≤ d - 3
             · exact ax n
             · exfalso
               have an:2≤ g2:=by
                 by_contra hlt
                 have ao:0< g2:=_ao (by simp [B2]) (fun x hx=>by
                   rcases mem_add.mp hx with h|h
                   · exact (mem_cons.mp h).elim (fun h'=>by omega) (fun hx'=>e x hx')
                   · exact (mem_cons.mp h).elim (fun h'=>by omega) (fun hy'=>g x hy'))
                 have:g2=1:=by omega
                 rw [this,one_mul] at n;omega
               have r:∀ x ∈ br+cr,g1*g2≤ x:=fun x hx=>by
                 have h1:g1 ∣ x:=gcd_dvd (by
                   rcases mem_add.mp hx with h|h
                   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
                 have h2:g2 ∣ x:=gcd_dvd (by
                   rcases mem_add.mp hx with h|h
                   · exact mem_add.mpr (Or.inl (mem_cons_of_mem h))
                   · exact mem_add.mpr (Or.inr (mem_cons_of_mem h)))
                 have ag:0< x:=by rcases mem_add.mp hx with h|h;exact e x h;exact g x h
                 exact _a4 ag (a6.mul_dvd_of_dvd_of_dvd h1 h2)
               have i:=_e r;rw [sum_add,card_add] at i
               have ay:g1≤ w - 2:=_a4 (by omega) (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
               have az:g1≤ v - 2:=_a4 (by omega) (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _))))
               have b0:g2≤ w - 3:=_a4 (by omega) (gcd_dvd (mem_add.mpr (Or.inl (mem_cons_self _ _))))
               have b1:g2≤ v - 3:=_a4 (by omega) (gcd_dvd (mem_add.mpr (Or.inr (mem_cons_self _ _))))
               have ah:3≤ g1∨3≤ g2:=by
                 by_contra hno;push Not at hno
                 have h1:g1=2:=by omega
                 have h2:g2=2:=by omega
                 rw [h1,h2] at a6;exact absurd a6 (by decide)
               rcases ah with ak|al
               · have a1:g2+3≤ w:=by omega
                 have a2:g2+3≤ v:=by omega
                 have b2:3*g2≤ g1*g2:=Nat.mul_le_mul_right g2 ak
                 have t:(br.card+cr.card)*(3*g2)≤ br.sum+cr.sum :=
                   le_trans (mul_le_mul_left _ b2) i
                 have b3:2*(g2*K+3)≤2*d:=by dsimp only [K];nlinarith only [t,a1,a2,aa,ab]
                 exact n (by omega)
               · have a3:g1+2≤ w:=by omega
                 have a4:g1+2≤ v:=by omega
                 have b2:3*g1≤ g1*g2:=by rw [mul_comm 3 g1];exact mul_le_mul_left g1 al
                 have t:(br.card+cr.card)*(3*g1)≤ br.sum+cr.sum :=
                   le_trans (mul_le_mul_left _ b2) i
                 have b3:2*(g1*K+2)≤2*d:=by dsimp only [K];nlinarith only [t,a3,a4,aa,ab]
                 exact l (by omega)
       · have o:w=2∨v=2:=by omega
         have j:∀ {v0:ℕ} {X Y:Multiset ℕ},2≤ v0 →
             1≤ X.card→1≤ Y.card→(∀ x ∈ X,1≤ x)→(∀ y ∈ Y,1≤ y) →
             2+X.sum=d→ v0+Y.sum=d→ X.card+Y.card+2*h+1=f →
             _J d f (2::ₘX) (v0::ₘY) 2 v0:=by
           intro v0 X Y hv02 b4 hY1 ai aj b6 b7 b8
           by_cases b5:4≤ v0
           · have af:_aL (d - 2) (f - 2) X (1::ₘ(v0 - 3)::ₘY):=by
               by_cases au:h=1
               · subst au
                 have bi:(X+(1::ₘ(v0 - 3)::ₘY)).gcd=1 :=
                   _M (mem_add.mpr (Or.inr (mem_cons_self 1 _)))
                 have ae:=_L (X.card+(1::ₘ(v0 - 3)::ₘY).card) (d:=d - 2) rfl
                   (card_pos.mp b4) (by simp) ai
                   (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega)
                     (fun hy1=>(mem_cons.mp hy1).elim (fun h=>by omega) (fun hy2=>aj y hy2)))
                   (by omega) (by rw [sum_cons,sum_cons];omega)
                   (by rw [bi,one_mul,card_cons,card_cons];omega)
                 exact _S rfl (by simp only [card_cons];omega) (_a5 ae)
               · exact _ae (h - 1) (d:=d - 2) (f:=f - 2)
                   (by omega) (by omega) (by omega) (card_pos.mp b4) (by simp) ai
                   (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega)
                     (fun hy1=>(mem_cons.mp hy1).elim (fun h=>by omega) (fun hy2=>aj y hy2)))
                   (by omega) (by rw [sum_cons,sum_cons];omega)
                   (by simp only [card_cons];omega)
             exact _u (by omega) (by omega) (_cL (d:=d - 2) (f:=f - 2) (by omega) (by omega) b5 af)
           · by_cases hv3:v0=3
             · subst hv3
               by_cases bd:f< d
               · have a:=_ae h (d:=d - 2) (f:=f - 1) (b:=X) (c:=1::ₘY)
                   hh (by omega) (by omega) (card_pos.mp b4) (by simp) ai
                   (fun y hy=>(mem_cons.mp hy).elim (fun h=>by omega) (fun hy'=>aj y hy'))
                   (by omega) (by rw [sum_cons];omega) (by rw [card_cons];omega)
                 have h1:=_aS (d:=d - 2) (f:=f - 1) (by omega) (by omega) a
                 have h2:=_aF 1 (d:=d - 2+1) (f:=f - 1+1) (by omega) h1
                 exact _u (by omega) (by omega) h2
               · exact _u rfl (by omega)
                   (_cN d hh ai aj b6 b7 (by simp only [card_cons];omega))
             · have a7:v0=2:=by omega
               subst a7
               exact _cW d hh ap aq ai aj b6 b7 (by simp only [card_cons];omega)
         rcases o with rfl|rfl
         · exact j (by omega) ac ad e g aa ab as
         · exact _W (j (by omega) ad ac g e ab aa (by omega))
private lemma _a2 {α : Type*} {x : α} {s t:Multiset α} (h:x::ₘs=x::ₘt):s=t:=by
 have h':{x}+s={x}+t:=by simpa only [singleton_add] using h
 exact add_left_cancel h'
private lemma _bE {d:ℕ} {X Y Z a b c:Multiset ℕ} (q:({X,Y,Z}:Multiset (Multiset ℕ))={a,b,c}) (h:∃ x y z:Perm (Fin d), fullCycleType x=X∧fullCycleType y=Y∧fullCycleType z=Z∧x*y*z=1∧Transitive x y z):∃ x y z:Perm (Fin d), fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c∧x*y*z=1∧Transitive x y z:=by
 have f:X::ₘY::ₘ{Z}=a::ₘb::ₘ{c}:=q
 have i:X ∈ (a::ₘb::ₘ{c}:Multiset (Multiset ℕ)):=by rw [← f];exact mem_cons_self _ _
 simp only [mem_cons,mem_singleton] at i;rcases i with r|s|t
 · rw [r] at f h;have h2:Y::ₘ{Z}=b::ₘ{c}:=_a2 f
   have e:Y ∈ (b::ₘ{c}:Multiset (Multiset ℕ)):=by rw [← h2];exact mem_cons_self _ _
   simp only [mem_cons,mem_singleton] at e;rcases e with n|o
   · rw [n] at h2 h;have k:Z=c:=singleton_inj.mp (_a2 h2);rw [k] at h;exact h
   · rw [o] at h2 h
     have j:c::ₘ{Z}=c::ₘ{b}:=by
      calc c::ₘ{Z}=b::ₘ{c}:=h2
       _=c::ₘ{b}:=by simp only [← singleton_add];abel
     have l:Z=b:=singleton_inj.mp (_a2 j);rw [l] at h;exact _aA h
 · rw [s] at f h
   have g:b::ₘY::ₘ{Z}=b::ₘa::ₘ{c}:=by
     calc b::ₘY::ₘ{Z}=a::ₘb::ₘ{c}:=f
      _=b::ₘa::ₘ{c}:=by simp only [← singleton_add];abel
   have h2:Y::ₘ{Z}=a::ₘ{c}:=_a2 g
   have e:Y ∈ (a::ₘ{c}:Multiset (Multiset ℕ)):=by rw [← h2];exact mem_cons_self _ _
   simp only [mem_cons,mem_singleton] at e;rcases e with p|o
   · rw [p] at h2 h;have k:Z=c:=singleton_inj.mp (_a2 h2);rw [k] at h;exact _aA (_az h)
   · rw [o] at h2 h
     have j:c::ₘ{Z}=c::ₘ{a}:=by
      calc c::ₘ{Z}=a::ₘ{c}:=h2
       _=c::ₘ{a}:=by simp only [← singleton_add];abel
     have m:Z=a:=singleton_inj.mp (_a2 j);rw [m] at h;exact _az (_az h)
 · rw [t] at f h
   have g:c::ₘY::ₘ{Z}=c::ₘa::ₘ{b}:=by
     calc c::ₘY::ₘ{Z}=a::ₘb::ₘ{c}:=f
      _=c::ₘa::ₘ{b}:=by simp only [← singleton_add];abel
   have h2:Y::ₘ{Z}=a::ₘ{b}:=_a2 g
   have e:Y ∈ (a::ₘ{b}:Multiset (Multiset ℕ)):=by rw [← h2];exact mem_cons_self _ _
   simp only [mem_cons,mem_singleton] at e;rcases e with p|n
   · rw [p] at h2 h;have l:Z=b:=singleton_inj.mp (_a2 h2);rw [l] at h;exact _az h
   · rw [n] at h2 h
     have j:b::ₘ{Z}=b::ₘ{a}:=by
      calc b::ₘ{Z}=a::ₘ{b}:=h2
       _=b::ₘ{a}:=by simp only [← singleton_add];abel
     have m:Z=a:=singleton_inj.mp (_a2 j);rw [m] at h;exact _aA (_az (_az h))
private lemma _c8 {X Y Z a b c:Multiset ℕ} (g:({X,Y,Z}:Multiset (Multiset ℕ))={a,b,c}) {P:Multiset ℕ → Prop} (ha:P a) (hb:P b) (hc:P c):P X∧P Y∧P Z:=by
 have e:X::ₘY::ₘ{Z}=a::ₘb::ₘ{c}:=g
 have d:∀ m ∈ (X::ₘY::ₘ{Z}:Multiset (Multiset ℕ)),P m:=by
  intro m hm;have f:m ∈ (a::ₘb::ₘ{c}:Multiset (Multiset ℕ)):=e ▸ hm;simp only [mem_cons,mem_singleton] at f
  rcases f with rfl|rfl|rfl <;> assumption
 exact ⟨d X (mem_cons_self _ _), d Y (mem_cons_of_mem (mem_cons_self _ _)), d Z (mem_cons_of_mem (mem_cons_of_mem (Multiset.mem_singleton_self _)))⟩
private lemma _cr {X Y Z a b c:Multiset ℕ} (d:({X,Y,Z}:Multiset (Multiset ℕ))={a,b,c}):X.card+Y.card+Z.card=a.card+b.card+c.card:=by
 have h:=congrArg (fun s:Multiset (Multiset ℕ)=>(s.map Multiset.card).sum) d
 have hL:(({X,Y,Z}:Multiset (Multiset ℕ)).map Multiset.card).sum =
   X.card+Y.card+Z.card:=by
  change ((X::ₘY::ₘ{Z}).map Multiset.card).sum=X.card+Y.card+Z.card
  simp only [Multiset.map_cons,Multiset.map_singleton,sum_cons, Multiset.sum_singleton]
  omega
 have hR:(({a,b,c}:Multiset (Multiset ℕ)).map Multiset.card).sum =
   a.card+b.card+c.card:=by
  change ((a::ₘb::ₘ{c}).map Multiset.card).sum=a.card+b.card+c.card
  simp only [Multiset.map_cons,Multiset.map_singleton,sum_cons, Multiset.sum_singleton]
  omega
 omega
private lemma _bs {m:Multiset ℕ} (c:∀ x ∈ m,1≤ x):m.card=m.count 1+(m.filter (2≤ ·)).card:=by
 have b:=Multiset.filter_add_not (fun x:ℕ => 2≤ x) m;have a:=congrArg Multiset.card b;rw [card_add] at a
 have d:(m.filter (fun x=>¬ 2≤ x)).card=m.count 1:=by
  rw [Multiset.count_eq_card_filter_eq]
  congr 1
  exact Multiset.filter_congr (fun x hx=>by have:=c x hx;omega)
 rw [d] at a;omega
private lemma _as {L:List ℕ} (b:∀ x ∈ L,1≤ x):L.length≤ L.sum:=by
 induction L with
 | nil=>simp
 | cons a t ih =>
  simp only [length_cons,List.sum_cons]
  have ha:=b a (by simp)
  have ht:=ih (fun x hx=>b x (by simp [hx]))
  omega
private lemma _aJ {d:ℕ} {p:Perm (Fin d)} {u:Fin d} (h2:oL p u=2):p (p u)=u∧p u≠ u:=by
 have a:p u≠ u:=fun hf=>by have:=(_s p u).mpr hf;omega
 have e:(p.cycleOf u).IsCycle:=Equiv.Perm.isCycle_cycleOf p a
 have b:orderOf (p.cycleOf u)=2:=by rw [Equiv.Perm.IsCycle.orderOf e,← _an a];exact h2
 have c:(p.cycleOf u) ^ 2=1:=by rw [← b,pow_orderOf_eq_one]
 have f:(p ^ 2) u=u:=by have:=congrArg (fun q:Perm (Fin d)=>q u) c;simpa [Equiv.Perm.cycleOf_pow_apply_self] using this
 exact ⟨by simpa [sq] using f,a⟩
private lemma _bt {d:ℕ} {p:Perm (Fin d)} {u v:Fin d} (h2:oL p u=2) (f:p.SameCycle u v):v=u∨v=p u:=by
 rcases _aJ h2 with ⟨e,_⟩;rcases f with ⟨k,rfl⟩
 have a:∀ n:ℕ,(p ^ n) u=u∨(p ^ n) u=p u:=by
  intro n;induction n with
  | zero=>exact Or.inl rfl
  | succ n ih =>
   rw [pow_succ',mul_apply];rcases ih with h|h
   · exact Or.inr (by rw [h])
   · exact Or.inl (by rw [h,e])
 have b:p⁻¹ u=p u:=by rw [inv_eq_iff_eq];exact e.symm
 cases k with
 | ofNat n=>simpa using a n
 | negSucc n =>
  have c:∀ m:ℕ,(p⁻¹ ^ m) u=u∨(p⁻¹ ^ m) u=p u:=by
   intro m;induction m with
   | zero=>exact Or.inl rfl
   | succ m ih =>
     rw [pow_succ',mul_apply];rcases ih with h|h
     · exact Or.inr (by rw [h,b])
     · exact Or.inl (by rw [h,_T])
  simpa [zpow_negSucc,inv_pow] using c (n+1)
private def _n (d p q s:ℕ) (bC bP bQ:List ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (fp fq:Fin d) (uC uP uQ:List (Fin d)),
  x*y*z=1∧Transitive x y z ∧
  fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
  fullCycleType y=((bC ++ bP ++ bQ:List ℕ):Multiset ℕ) ∧
  fullCycleType z=Multiset.replicate (d / 2) 2 ∧
  2*(d / 2)=d ∧
  oL x fp=p∧oL x fq=q∧¬ x.SameCycle fp fq ∧
  uC.map (oL y)=bC∧uP.map (oL y)=bP∧uQ.map (oL y)=bQ ∧
  (uC ++ uP ++ uQ).Pairwise (fun a b=>¬ y.SameCycle a b) ∧
  (∀ u ∈ uC,(∃ a,y.SameCycle u a∧x.SameCycle (y a) fp)∧(∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)) ∧
  (∀ u ∈ uP,∃ a,y.SameCycle u a∧x.SameCycle (y a) fp) ∧
  (∀ u ∈ uQ,∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)
private lemma _n.swap_pq {d p q s:ℕ} {bC bP bQ:List ℕ} (h:_n d p q s bC bP bQ):_n d q p s bC bQ bP:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,b,e,f,g,i,j, k,l,m,n,o,r,t,c,v,w⟩
 refine ⟨x,y,z,fq,fp,uC,uQ,uP,b,e,?_,?_,i,j,l,k, fun h=>m h.symm,n,r,o,?_,fun u hu=>⟨(c u hu).2,(c u hu).1⟩,w,v⟩
 · rw [f,cons_swap]
 · rw [g]
   have a:(bC ++ bP ++ bQ).Perm (bC ++ bQ ++ bP):=by rw [append_assoc,append_assoc];exact List.Perm.append_left bC List.perm_append_comm
   exact coe_eq_coe.mpr a
 · have a:(uC ++ uP ++ uQ).Perm (uC ++ uQ ++ uP):=by rw [append_assoc,append_assoc];exact List.Perm.append_left uC List.perm_append_comm
   exact (a.pairwise_iff (fun {_ _} h h'=>h h'.symm)).mp t
private lemma _n.perm {d p q s:ℕ} {bC bC' bP bP' bQ bQ':List ℕ} (hC:bC.Perm bC') (hP:bP.Perm bP') (hQ:bQ.Perm bQ') (h:_n d p q s bC bP bQ):_n d p q s bC' bP' bQ':=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,g,l,m,n,o,r, t,v,w,a0,a1,a2,a3,a4,a5,a6⟩
 have c:∀ {b b':List ℕ},b.Perm b' →
    ∀ {u:List (Fin d)},u.map (oL y)=b→∃ u':List (Fin d),u.Perm u'∧u'.map (oL y)=b':=by
   intro b b' hp
   induction hp with
   | nil =>
    intro u hm;have hu:u=[]:=List.map_eq_nil_iff.mp hm;subst hu;exact ⟨[],List.Perm.refl _,rfl⟩
   | cons _ _ ih =>
    intro u hm;rcases u with _|⟨a,us⟩
    · simp at hm
    simp only [map_cons,List.cons.injEq] at hm;rcases ih hm.2 with ⟨us',hus',hms'⟩
    exact ⟨a :: us',hus'.cons a,by simp [hm.1,hms']⟩
   | swap _ _ _ =>
    intro u hm;rcases u with _|⟨a,_|⟨b,us⟩⟩
    · simp at hm
    · simp at hm
    simp only [map_cons,List.cons.injEq] at hm
    exact ⟨b :: a :: us,List.Perm.swap b a us,by simp [hm.1,hm.2.1,hm.2.2]⟩
   | trans _ _ ih1 ih2 =>
    intro u hm;rcases ih1 hm with ⟨u1,a7,a8⟩;rcases ih2 a8 with ⟨u2,a9,aa⟩;exact ⟨u2,a7.trans a9,aa⟩
 rcases c hC a0 with ⟨uC',i,hmC'⟩;rcases c hP a1 with ⟨uP',j,hmP'⟩;rcases c hQ a2 with ⟨uQ',k,hmQ'⟩;have e:(uC ++ uP ++ uQ).Perm (uC' ++ uP' ++ uQ'):=(i.append j).append k;have f:(bC ++ bP ++ bQ).Perm (bC' ++ bP' ++ bQ'):=(hC.append hP).append hQ
 refine ⟨x,y,z,fp,fq,uC',uP',uQ',g,l,m,?_,o,r, t,v,w,hmC',hmP',hmQ',?_, fun u hu=>a4 u (i.mem_iff.mpr hu), fun u hu=>a5 u (j.mem_iff.mpr hu), fun u hu=>a6 u (k.mem_iff.mpr hu)⟩
 · rw [n];exact coe_eq_coe.mpr f
 · exact (e.pairwise_iff (fun {_ _} h h'=>h h'.symm)).mp a3
private lemma _n.base_one:_n 2 1 1 0 [2] [] []:=by
 have b:(swap (0:Fin 2) 1).cycleType={2}:=by
   have a:(swap (0:Fin 2) 1).IsCycle:=Equiv.Perm.isCycle_swap (by decide)
   rw [a.cycleType];decide
 refine ⟨1,swap (0:Fin 2) 1,swap (0:Fin 2) 1,1,0,[0],[],[],
   by decide,?_,?_,?_,?_,by decide,?_,?_,?_,?_,rfl,rfl,
   by simp,?_,by simp,by simp⟩
 · rw [_B (by decide)]
   intro i j
   fin_cases i <;> fin_cases j
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨swap 0 1,subset_closure (by simp),by decide⟩
   · exact ⟨1,Subgroup.one_mem _,rfl⟩
 · simp [fullCycleType]
 · simp [fullCycleType,b]
 · simp [fullCycleType,b]
 · exact (_s (1:Perm (Fin 2)) 1).mpr rfl
 · exact (_s (1:Perm (Fin 2)) 0).mpr rfl
 · rintro ⟨k,hk⟩;simp at hk
 · have ho:oL (swap (0:Fin 2) 1) 0=2:=by
     have a:(swap (0:Fin 2) 1).IsCycle:=Equiv.Perm.isCycle_swap (by decide)
     rw [_an (by decide),a.cycleOf_eq (by decide)];decide
   simp [ho]
 · intro u hu;simp at hu;subst hu
   exact ⟨⟨0,SameCycle.refl _ 0,by simp [SameCycle.refl]⟩,
      ⟨1,⟨1,by decide⟩,by simp [SameCycle.refl]⟩⟩
private lemma _n.subdiv_cycle_core {d r:ℕ} (hr:1≤ r) (hd:d=2*r) (h:_n d r r 0 (List.replicate r 2) [] []):_n (d+2) (r+1) (r+1) 0 (List.replicate (r+1) 2) [] []:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,bv,d9,da,db,d2,hd2, d3,d4,cc,cg,dc,dd,d5,ch,_,_⟩
 have b2:uP=[]:=List.map_eq_nil_iff.mp dc;have b3:uQ=[]:=List.map_eq_nil_iff.mp dd;subst b2;subst b3
 have be:uC≠[]:=by intro h0;rw [h0] at cg;simp at cg;omega
 rcases List.exists_cons_of_ne_nil be with ⟨u0,ci,bw⟩
 have ag:u0 ∈ uC:=by rw [bw];simp
 have b4:oL y u0=2:=by
   have cj:oL y u0 ∈ List.replicate r 2:=by rw [← cg];exact mem_map.mpr ⟨u0,ag,rfl⟩
   exact (List.mem_replicate.mp cj).2
 rcases (ch u0 ag).1 with ⟨a1,cd,ap⟩;rcases (ch u0 ag).2 with ⟨a2,d1,aq⟩
 have aj:oL y a1=2:=by rw [← _a cd];exact b4
 have b5:y.SameCycle a1 a2:=cd.symm.trans d1
 have b6:a1≠ a2:=by intro d7;subst d7;exact cc (ap.symm.trans aq)
 rcases _aJ aj with ⟨ce,_⟩
 have bf:a2=y a1:=by
   rcases _bt aj b5 with h0|h0
   · exact absurd h0.symm b6
   · exact h0
 let u:Fin d:=a1
 have a0:x.SameCycle u fq:=by
   have:y a2=u:=by rw [bf,ce]
   rw [← this];exact aq
 have c1:oL z u=2:=by have hm:=_X z u;rw [d2,mem_replicate] at hm;exact hm.2
 rcases _aJ c1 with ⟨ai,bx⟩;let v:Fin d:=z u
 have q:x.SameCycle v fp:=by
   have ck:x (y u)=v:=by
     calc x (y u)=x (y (z v)):=by rw [ai]
       _=(x*y*z) v:=by simp [mul_apply]
       _=v:=by rw [bv];rfl
   have h1:x.SameCycle (y u) v:=⟨1,by simpa using ck⟩
   exact h1.symm.trans ap
 have cf:(0:Fin (d+2))≠1:=by intro h;have:=congrArg Fin.val h;simp at this
 have bg:(1:Fin (d+2))≠0:=cf.symm
 have m:(1:Fin (d+2))=(0:Fin (d+1)).succ:=by ext;simp
 let s2:Fin d→ Fin (d+2):=fun i=>i.succ.succ;have e:∀ i:Fin d,s2 i≠0:=fun i=>Fin.succ_ne_zero _
 have c:∀ i:Fin d,s2 i≠1:=fun i h=>by
   rw [m] at h;exact Fin.succ_ne_zero i (Fin.succ_injective _ h)
 have l:Function.Injective s2:=fun _ _ h=>Fin.succ_injective _ (Fin.succ_injective _ h);let t:Perm (Fin (d+2)):=swap (0:Fin (d+2)) (s2 u);let x0:Perm (Fin (d+2)):=_f (_f x);let y0:Perm (Fin (d+2)):=_f (_f y);let z0:Perm (Fin (d+2)):=_f (_f z);let x':Perm (Fin (d+2)):=swap (s2 v) 1*swap (s2 u) 0*x0;let y':Perm (Fin (d+2)):=y0*swap (0:Fin (d+2)) 1;let z':Perm (Fin (d+2)):=t*z0*t*swap (1:Fin (d+2)) (s2 u);have c2:x0 0=0:=_x _
 have c3:x0 1=1:=by rw [m];simp only [x0,_p,_x]
 have ar:∀ i:Fin d,x0 (s2 i)=s2 (x i):=fun i=>by simp only [x0,s2,_p]
 have bb:y0 0=0:=_x _
 have ak:y0 1=1:=by rw [m];simp only [y0,_p,_x]
 have af:∀ i:Fin d,y0 (s2 i)=s2 (y i):=fun i=>by simp only [y0,s2,_p]
 have as:z0 0=0:=_x _
 have au:z0 1=1:=by rw [m];simp only [z0,_p,_x]
 have aa:∀ i:Fin d,z0 (s2 i)=s2 (z i):=fun i=>by simp only [z0,s2,_p]
 have a4:s2 v≠ s2 u:=fun h=>bx (l h)
 have ab:∀ i:Fin d,x (y (z i))=i:=fun i=>by
   have:=congrArg (fun p:Perm (Fin d)=>p i) bv;simpa [mul_apply] using this
 have c4:x'*y'*z'=1:=by
   refine Equiv.ext fun w => ?_
   refine Fin.cases ?_ (fun w1=>Fin.cases ?_ (fun i => ?_) w1) w
   · simp only [mul_apply,Perm.one_apply,x',y',z',t]
     rw [swap_apply_of_ne_of_ne cf (e u).symm, swap_apply_left,aa,swap_apply_of_ne_of_ne (e v) a4, swap_apply_of_ne_of_ne (e v) (c v),af,ar,ab, swap_apply_left,swap_apply_of_ne_of_ne (e v).symm cf]
   · rw [← m];simp only [mul_apply,Perm.one_apply,x',y',z',t]
     rw [swap_apply_left,swap_apply_right,as,swap_apply_left,
       swap_apply_of_ne_of_ne (e u) (c u),af,ar,
       show x (y u)=v from by rw [← ai];exact ab v,
       swap_apply_of_ne_of_ne a4 (e v),swap_apply_left]
   · change (x'*y'*z') (s2 i)=s2 i
     by_cases ba:i=u
     · subst ba;simp only [mul_apply,x',y',z',t]
       rw [swap_apply_right,swap_apply_of_ne_of_ne bg (c u).symm, au,swap_apply_of_ne_of_ne bg (c u).symm, swap_apply_right,bb,c2,swap_apply_right, swap_apply_of_ne_of_ne a4.symm (c u)]
     · by_cases c0:i=v
       · subst c0;simp only [mul_apply,x',y',z',t]
         rw [swap_apply_of_ne_of_ne (c v) a4, swap_apply_of_ne_of_ne (e v) a4,aa,ai, swap_apply_right,swap_apply_left,ak,c3, swap_apply_of_ne_of_ne (c u).symm bg,swap_apply_right]
       · have a6:z i≠ u:=fun h=>c0 (z.injective (by rw [h];exact ai.symm))
         have c5:z i≠ v:=fun h=>ba (z.injective h);simp only [mul_apply,x',y',z',t]
         rw [swap_apply_of_ne_of_ne (c i) (fun h=>ba (l h)), swap_apply_of_ne_of_ne (e i) (fun h=>ba (l h)), aa, swap_apply_of_ne_of_ne (e (z i)) (fun h=>a6 (l h)), swap_apply_of_ne_of_ne (e (z i)) (c (z i)), af,ar,ab, swap_apply_of_ne_of_ne (fun h=>ba (l h)) (e i), swap_apply_of_ne_of_ne (fun h=>c0 (l h)) (c i)]
 have cl:Transitive x' y' z':=by
   rw [_B c4];have bh:=(_B bv).mp d9;let G:=Subgroup.closure ({y',z'}:Set (Perm (Fin (d+2))))
   have c6:y' ∈ G:=subset_closure (by simp)
   have bz:z' ∈ G:=subset_closure (by simp)
   have b7:y' 0=1:=by simp only [y',mul_apply,swap_apply_left,ak]
   have c7:z' 1=s2 u:=by simp only [z',t,mul_apply,swap_apply_left,swap_apply_right,as]
   have cm:z' 0=s2 v:=by
     simp only [z',t,mul_apply]
     rw [swap_apply_of_ne_of_ne cf (e u).symm,swap_apply_left,aa, swap_apply_of_ne_of_ne (e v) a4]
   have bc:∀ i:Fin d,
       (∃ g ∈ G,g (s2 i)=s2 (y i))∧(∃ g ∈ G,g (s2 i)=s2 (z i)):=by
     intro i
     refine ⟨⟨y',c6,by
       simp only [y',mul_apply,swap_apply_of_ne_of_ne (e i) (c i),af]⟩,?_⟩
     by_cases ba:i=u
     · refine ⟨z'*y'⁻¹ * z',G.mul_mem (G.mul_mem bz (G.inv_mem c6)) bz,?_⟩
       have cn:z' (s2 u)=1:=by
         simp only [z',t,mul_apply]
         rw [swap_apply_right,swap_apply_of_ne_of_ne bg (c u).symm,au, swap_apply_of_ne_of_ne bg (c u).symm]
       have co:y'⁻¹ 1=0:=by rw [inv_eq_iff_eq];exact b7.symm
       rw [ba];simp only [mul_apply,cn,co,cm];rfl
     · by_cases c0:i=v
       · refine ⟨z'*y'*z',G.mul_mem (G.mul_mem bz c6) bz,?_⟩
         have cp:z' (s2 v)=0:=by
           simp only [z',t,mul_apply]
           rw [swap_apply_of_ne_of_ne (c v) a4, swap_apply_of_ne_of_ne (e v) a4,aa,ai,swap_apply_right]
         rw [c0];simp only [mul_apply,cp,b7,c7];exact congrArg s2 ai.symm
       · have a6:z i≠ u:=fun h=>c0 (z.injective (by rw [h];exact ai.symm))
         refine ⟨z',bz,?_⟩;simp only [z',t,mul_apply]
         rw [swap_apply_of_ne_of_ne (c i) (fun h=>ba (l h)), swap_apply_of_ne_of_ne (e i) (fun h=>ba (l h)), aa, swap_apply_of_ne_of_ne (e (z i)) (fun h=>a6 (l h))]
   have c8:∀ g0 ∈ Subgroup.closure ({y,z}:Set (Perm (Fin d))),
       ∀ i:Fin d,∃ g ∈ G,g (s2 i)=s2 (g0 i):=by
     intro g0 d0
     induction d0 using closure_induction with
     | mem s hs=>intro i;rcases hs with rfl|rfl;exact (bc i).1;exact (bc i).2
     | one=>intro i;exact ⟨1,G.one_mem,rfl⟩
     | mul f1 f2 _ _ ih1 ih2 =>
       intro i;rcases ih2 i with ⟨g2,de,h2⟩;rcases ih1 (f2 i) with ⟨g1,df,h1⟩
       exact ⟨g1*g2,G.mul_mem df de,by simp [h2,h1]⟩
     | inv f _ ih =>
       intro i;rcases ih (f⁻¹ i) with ⟨g,hg,h⟩;refine ⟨g⁻¹,G.inv_mem hg,?_⟩
       have h':g (s2 (f⁻¹ i))=s2 i:=by simpa using h
       rw [← h',_T g]
   have al:∀ w:Fin (d+2),∃ g ∈ G,g 0=w:=by
     intro w
     refine Fin.cases ⟨1,G.one_mem,rfl⟩ (fun w1=>Fin.cases ?_ (fun i => ?_) w1) w
     · rw [← m];exact ⟨y',c6,b7⟩
     · rcases bh u i with ⟨g0,d0,dg⟩;rcases c8 g0 d0 u with ⟨g,hg,dh⟩
       exact ⟨g*z'*y',G.mul_mem (G.mul_mem hg bz) c6,
         by simp only [mul_apply,b7,c7,dh,dg];rfl⟩
   intro a b;rcases al a with ⟨ga,di,ha⟩;rcases al b with ⟨gb,dj,hb⟩
   exact ⟨gb*ga⁻¹,G.mul_mem dj (G.inv_mem di),by simp [← ha,hb]⟩
 have bi:∀ i j:Fin d,x0.SameCycle (s2 i) (s2 j)↔x.SameCycle i j:=fun i j=>by
   simp only [x0,s2,_g]
 have ac:∀ i:Fin d,¬ x0.SameCycle (s2 i) 0:=fun i=>_b (_f x) i.succ
 have a7:∀ i:Fin d,¬ x0.SameCycle (s2 i) 1:=fun i h=>by
   rw [m] at h;exact _b x i ((_g (_f x) i.succ 0).mp h)
 have ad:¬ x0.SameCycle 0 1:=fun h=>by
   rw [m] at h;exact _b (_f x) 0 h.symm
 have ae:∀ i:Fin d,oL x0 (s2 i)=oL x i:=fun i=>by simp only [x0,s2,_m]
 have am:oL x0 0=1:=_C _
 have an:oL x0 1=1:=by rw [m];simp only [x0,_m,_C]
 have bj:¬ x0.SameCycle (s2 u) (s2 v):=fun hc =>
   cc (q.symm.trans (((bi u v).mp hc).symm.trans a0))
 have bk:¬ x0.SameCycle 0 (s2 v):=fun hc=>ac v hc.symm;let x1:Perm (Fin (d+2)):=swap (s2 u) 0*x0
 have a3:¬ x1.SameCycle (s2 v) 1:=by intro hsc;have h:=(_F x0 bj bk (y:=1)).mp hsc;exact a7 v h
 have cq:fullCycleType x1+{r}=(r::ₘr::ₘ{1})+{r+1}:=by
   have h:=_R x0 (ac u)
   have bl:fullCycleType x0=fullCycleType x+{1}+{1}:=by simp only [x0,_G]
   rw [bl,da,ae,am,_a a0,d4] at h;have a8:({r,1}:Multiset ℕ)={r}+{1}:=rfl;rw [a8] at h
   have h2:fullCycleType x1+{r}+{1}=((r::ₘr::ₘ{1})+{r+1})+{1}:=by simpa [x1,replicate_zero,← singleton_add,add_assoc,add_comm,add_left_comm] using h
   exact add_right_cancel h2
 have cr:fullCycleType x'=(r+1)::ₘ(r+1)::ₘMultiset.replicate 0 1:=by
   have b8:fullCycleType x1=(r+1)::ₘr::ₘ{1}:=by
     have h1:fullCycleType x1+{r}=((r+1)::ₘr::ₘ{1})+{r}:=by rw [cq];simp only [← singleton_add];abel
     exact add_right_cancel h1
   have h:=_R x1 a3
   have c9:oL x1 (s2 v)=r:=by rw [_a1 x0 bj bk,ae,_a q,d3]
   have ca:oL x1 1=1:=by rw [_a1 x0 (a7 u) ad,an]
   rw [c9,ca,b8] at h;have a8:({r,1}:Multiset ℕ)={r}+{1}:=rfl;rw [a8] at h
   have h2:fullCycleType (swap (s2 v) 1*x1)+({r}+{1}) =
       ((r+1)::ₘ(r+1)::ₘMultiset.replicate 0 1)+({r}+{1}):=by
     rw [h];simp only [replicate_zero,← singleton_add,add_zero];abel
   have h3:=add_right_cancel h2;have b9:x'=swap (s2 v) 1*x1:=mul_assoc _ _ _;rw [b9];exact h3
 have av:¬ y0.SameCycle 0 1:=fun h=>by
   rw [m] at h;exact _b (_f y) 0 h.symm
 have ao:oL y0 1=1:=by rw [m];simp only [y0,_m,_C]
 have cs:fullCycleType y'=((List.replicate (r+1) 2 ++ [] ++ []:List ℕ):Multiset ℕ):=by
   have h:=_v y0 av
   have bl:fullCycleType y0=fullCycleType y+{1}+{1}:=by simp only [y0,_G]
   rw [bl,db,_C,ao] at h;have a8:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [a8] at h
   have h2:fullCycleType y'+({1}+{1})=(2::ₘ((List.replicate r 2:List ℕ):Multiset ℕ))+({1}+{1}):=by simpa [y',List.append_nil,← singleton_add,add_assoc,add_comm,add_left_comm] using h
   have h3:=add_right_cancel h2;simpa [List.replicate_succ,List.append_nil] using h3
 have ct:fullCycleType z'=Multiset.replicate ((d+2) / 2) 2:=by
   let z1:Perm (Fin (d+2)):=t*z0*t
   have bm:fullCycleType z1=fullCycleType z0:=by
     have:z1=t*z0*t⁻¹ := by simp [z1,t]
     rw [this,_aV]
   have aw:z1 1=1:=by
     simp only [z1,t,mul_apply]
     rw [swap_apply_of_ne_of_ne bg (c u).symm,au, swap_apply_of_ne_of_ne bg (c u).symm]
   have bn:z1 (s2 u)=s2 u:=by simp only [z1,t,mul_apply,swap_apply_right,as,swap_apply_left]
   have cu:¬ z1.SameCycle 1 (s2 u):=by
     rintro ⟨k,hk⟩
     have cv:(z1 ^ k) 1=1:=by
       have:∀ n:ℕ,(z1 ^ n) 1=1:=fun n=>by
         induction n with|zero=>rfl|succ n ih=>rw [pow_succ',mul_apply,ih,aw]
       have cb:z1⁻¹ 1=1:=by rw [inv_eq_iff_eq];exact aw.symm
       have cw:∀ n:ℕ,(z1⁻¹ ^ n) 1=1:=fun n=>by
         induction n with|zero=>rfl|succ n ih=>rw [pow_succ',mul_apply,ih,cb]
       cases k with
       | ofNat n=>simpa using this n
       | negSucc n=>simpa [zpow_negSucc,inv_pow] using cw (n+1)
     exact c u (cv ▸ hk).symm
   have h:=_v z1 cu
   rw [bm,show fullCycleType z0=fullCycleType z+{1}+{1} from by simp only [z0,_G],
     d2,(_s z1 1).mpr aw,(_s z1 (s2 u)).mpr bn] at h
   have a8:({1,1}:Multiset ℕ)={1}+{1}:=rfl;rw [a8] at h
   have h2:fullCycleType z'+({1}+{1}) =
       (2::ₘMultiset.replicate (d / 2) 2)+({1}+{1}):=by
     simpa [z',← singleton_add,add_assoc,add_comm,add_left_comm] using h
   have h3:=add_right_cancel h2
   have cx:(d+2) / 2=d / 2+1:=by omega
   rw [cx,replicate_succ];exact h3
 have a9:∀ i j:Fin d,y'.SameCycle (s2 i) (s2 j)↔y.SameCycle i j:=by
   intro i j;have bo:¬ y0.SameCycle 0 (s2 i):=fun h=>_b (_f y) i.succ h.symm
   have bp:¬ y0.SameCycle 1 (s2 i):=fun h=>by
     rw [m] at h;exact _b y i ((_g (_f y) 0 i.succ).mp h).symm
   rw [_ak y0 bo bp];simp only [y0,s2,_g]
 have ax:∀ i:Fin d,¬ y'.SameCycle 0 (s2 i):=by
   intro i hsc;rcases (_l y0 av (s2 i)).mp hsc with h0|h1
   · exact _b (_f y) i.succ h0.symm
   · rw [m] at h1;exact _b y i ((_g (_f y) 0 i.succ).mp h1).symm
 have ay:oL y' 0=2:=by rw [_N y0 av,_C,ao]
 have az:∀ i:Fin d,oL y' (s2 i)=oL y i:=by
   intro i;have bo:¬ y0.SameCycle 0 (s2 i):=fun h=>_b (_f y) i.succ h.symm
   have bp:¬ y0.SameCycle 1 (s2 i):=fun h=>by
     rw [m] at h;exact _b y i ((_g (_f y) 0 i.succ).mp h).symm
   rw [_U y0 bo bp];simp only [y0,s2,_m]
 have a5:∀ i:Fin d,¬ x1.SameCycle 1 (s2 i):=by intro i hc;exact a7 i ((_F x0 (a7 u) ad (y:=s2 i)).mp hc).symm
 have ah:x'=swap (s2 v) 1*x1:=mul_assoc _ _ _
 have o:∀ i j:Fin d,x'.SameCycle (s2 i) (s2 j)↔x.SameCycle i j:=by
   intro i j
   have h1:x1.SameCycle (s2 i) (s2 j)↔x.SameCycle i j:=by simp only [x1,x0,s2,_K,_g]
   have h2:x'.SameCycle (s2 i) (s2 j)↔x1.SameCycle (s2 i) (s2 j):=by
     rw [ah]
     by_cases hsc:x1.SameCycle (s2 v) (s2 i)
     · rw [show (swap (s2 v) 1*x1).SameCycle (s2 i) (s2 j) ↔
           (swap (s2 v) 1*x1).SameCycle (s2 v) (s2 j) from
         ⟨fun h=>((_j x1 a3 (s2 i)).mpr (Or.inl hsc)).trans h, fun h=>((_j x1 a3 (s2 i)).mpr (Or.inl hsc)).symm.trans h⟩,
         _j x1 a3 (s2 j)]
       constructor
       · rintro (hj|hj)
         · exact hsc.symm.trans hj
         · exact absurd hj (a5 j)
       · intro d8;exact Or.inl (hsc.trans d8)
     · exact _F x1 hsc (a5 i) (y:=s2 j)
   exact h2.trans h1
 have bq:oL x' (s2 fp)=r+1:=by
   have hsc:x'.SameCycle (s2 v) (s2 fp):=(o v fp).mpr q;rw [← _a hsc,ah,_ah x1 a3]
   have c9:oL x1 (s2 v)=r:=by rw [_a1 x0 bj bk,ae,_a q,d3]
   have ca:oL x1 1=1:=by rw [_a1 x0 (a7 u) ad,an]
   omega
 have br:oL x' (s2 fq)=r+1:=by
   have cy:x1.SameCycle (s2 u) (s2 fq):=by simp only [x1,x0,s2,_K,_g];exact a0
   have bs:¬ x1.SameCycle (s2 v) (s2 fq):=by
     intro hc
     have:x.SameCycle v fq:=by simpa [x1,x0,s2,_K,_g] using hc
     exact cc (q.symm.trans this)
   rw [ah,_a1 x1 bs (a5 fq),← _a cy, _ah x0 (ac u),ae,am,_a a0,d4]
 have b0:x'.SameCycle 1 (s2 fp):=by have h1:x'.SameCycle (s2 v) 1:=(_j x1 a3 1).mpr (Or.inr (SameCycle.refl _ 1));exact h1.symm.trans ((o v fp).mpr q)
 have b1:x'.SameCycle 0 (s2 fq):=by
   have cz:x1.SameCycle (s2 u) 0:=(_j x0 (ac u) 0).mpr (Or.inr (SameCycle.refl _ 0))
   have d6:x1.SameCycle 0 (s2 fq):=cz.symm.trans (by
     simp only [x1,x0,s2,_K,_g];exact a0)
   have bt:¬ x1.SameCycle (s2 v) 0:=fun hc=>by
     have:x1.SameCycle (s2 v) (s2 u):=hc.trans cz.symm
     have:x.SameCycle v u:=by simpa [x1,x0,s2,_K,_g] using this
     exact cc (q.symm.trans (this.trans a0))
   have bu:¬ x1.SameCycle 1 0:=fun hc =>
     a5 u (hc.trans cz.symm)
   exact (_F x1 bt bu (y:=s2 fq)).mpr d6
 refine ⟨x',y',z',s2 fp,s2 fq,0 :: uC.map s2,[],[],
   c4,cl,cr,cs,ct,by omega,bq,br,
   fun hc=>cc ((o fp fq).mp hc),?_,rfl,rfl,?_,?_,by simp,by simp⟩
 · simp only [map_cons,map_map,ay,List.replicate_succ]
   congr 1
   simpa [Function.comp_def,az] using cg
 · simp only [List.append_nil,pairwise_cons,mem_map,forall_exists_index,and_imp,
     forall_apply_eq_imp_iff₂]
   refine ⟨fun i _=>ax i,?_⟩;rw [pairwise_map];simp only [List.append_nil] at d5;exact d5.imp (fun {a b} hab hsc=>hab ((a9 a b).mp hsc))
 · intro w hw;rcases List.mem_cons.mp hw with rfl|hw'
   · refine ⟨⟨0,SameCycle.refl _ 0,by simpa [y',ak] using b0⟩,
             ⟨1,⟨1,by simp only [zpow_one,y',mul_apply,swap_apply_left,ak]⟩,
              by simpa [y',bb] using b1⟩⟩
   · rcases mem_map.mp hw' with ⟨i,hi,rfl⟩;rcases (ch i hi).1 with ⟨a,dk,dl⟩;rcases (ch i hi).2 with ⟨b,dm,dn⟩
     have bd:∀ k:Fin d,y' (s2 k)=s2 (y k):=fun k=>by
       simp only [y',mul_apply,swap_apply_of_ne_of_ne (e k) (c k),af]
     exact ⟨⟨s2 a,(a9 i a).mpr dk,by rw [bd];exact (o (y a) fp).mpr dl⟩,
            ⟨s2 b,(a9 i b).mpr dm,by rw [bd];exact (o (y b) fq).mpr dn⟩⟩
private lemma _n.subdiv_cycle {r:ℕ} (hr:1≤ r)
  (h:_n (2*r) r r 0 (List.replicate r 2) [] []) :
  _n (2*(r+1)) (r+1) (r+1) 0 (List.replicate (r+1) 2) [] [] :=
 _n.subdiv_cycle_core hr rfl h
private lemma _d0 (r:ℕ) (hr:1≤ r):_n (2*r) r r 0 (List.replicate r 2) [] []:=by
 induction r with
 | zero=>omega
 | succ r ih =>
  cases r with
  | zero=>exact _n.base_one
  | succ r'=>exact _n.subdiv_cycle (by omega) (ih (by omega))
private lemma _bY {d p q s:ℕ} {x y z:Perm (Fin d)} {fp fq a:Fin d} (ai:x*y*z=1) (aw:Transitive x y z) (ax:fullCycleType x=p::ₘq::ₘMultiset.replicate s 1) (ay:fullCycleType z=Multiset.replicate (d / 2) 2) (av:oL x fp=p) (az:oL x fq=q) (aj:¬ x.SameCycle fp fq) (a6:x.SameCycle (y a) fp):∃ (x2 y2 z2:Perm (Fin (d+2))), x2*y2*z2=1∧Transitive x2 y2 z2∧fullCycleType x2=(p+1)::ₘq::ₘMultiset.replicate (s+1) 1∧fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+2}∧fullCycleType z2=Multiset.replicate ((d+2) / 2) 2∧oL x2 fp.succ.succ=p+1∧oL x2 fq.succ.succ=q∧¬ x2.SameCycle fp.succ.succ fq.succ.succ∧(∀ e:Fin d,oL y2 e.succ.succ=if y.SameCycle a e then oL y e+2 else oL y e)∧(∀ e1 e2:Fin d,y2.SameCycle e1.succ.succ e2.succ.succ↔y.SameCycle e1 e2)∧(∀ e:Fin d,x.SameCycle (y e) fp→ x2.SameCycle (y2 e.succ.succ) fp.succ.succ)∧(∀ e:Fin d,x.SameCycle (y e) fq→ x2.SameCycle (y2 e.succ.succ) fq.succ.succ):=by
 rcases _bB ai aw a with ⟨ad,am,an,ao,ap,ae,af,t, g,m,_⟩
 let x1:=_f x*swap (y a).succ (0:Fin (d+1));let y1:=_f y*swap a.succ (0:Fin (d+1));let z1:=_f z
 have n:∀ i j:Fin d,x1.SameCycle i.succ j.succ↔x.SameCycle i j :=
   fun i j=>_o x (y a) i j
 have o:x1.SameCycle 0 fp.succ:=by
   have h1:x1.SameCycle (y a).succ 0 :=
     (_l (_f x) (_b x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((n (y a) fp).mpr a6)
 have a2:oL x1 fp.succ=p+1:=by
   have a1:x1.SameCycle (y a).succ fp.succ:=(n (y a) fp).mpr a6
   rw [← _a a1,_N (_f x) (_b x (y a)), _m,_C,_a a6,av]
 have a3:oL x1 fq.succ=q:=by
   have b0:¬ (_f x).SameCycle (y a).succ fq.succ:=fun hc =>
     aj (a6.symm.trans ((_g x (y a) fq).mp hc))
   rw [_U (_f x) b0 (fun hc=>_b x fq hc.symm), _m,az]
 have a7:fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=an;rw [_a a6,av,ax] at h1
   have h2:fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 rcases _bd ad am (0:Fin (d+1)) with ⟨ag,aq,ar,as,au, a0,a5,_,_⟩
 let t2:Perm (Fin (d+2)):=swap (0:Fin (d+1)).succ (0:Fin (d+2));let x2:=t2*_f x1*t2;let y2:=t2*_f y1;let z2:=_f z1*t2
 have c:∀ i:Fin d,t2 i.succ.succ=i.succ.succ:=fun i =>
   swap_apply_of_ne_of_ne (fun h=>Fin.succ_ne_zero i (Fin.succ_injective _ h)) (Fin.succ_ne_zero _)
 have b:∀ u v:Fin (d+2),x2.SameCycle (t2 u) (t2 v)↔(_f x1).SameCycle u v:=by
   intro u v
   have:x2=t2*_f x1*t2⁻¹ := by simp [x2,t2]
   rw [this];constructor
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     rw [conj_zpow] at hk;have:=congrArg (fun w=>t2⁻¹ w) hk;simpa [mul_apply] using this
   · rintro ⟨k,hk⟩;refine ⟨k,?_⟩
     rw [conj_zpow];simp [mul_apply,hk]
 have f:∀ i j:Fin d,x2.SameCycle i.succ.succ j.succ.succ↔x.SameCycle i j:=by intro i j;rw [← c i,← c j,b,_g,n]
 have l:∀ i:Fin d,oL x2 i.succ.succ=oL x1 i.succ:=by
   intro i
   have a8:(_w x2 i.succ.succ).card=(_w (_f x1) i.succ.succ).card:=by
     refine card_bij (fun w _=>t2 w) (fun w hw => ?_) (fun _ _ _ _ h=>t2.injective h)
       (fun w hw=>⟨t2 w,?_,by simp [t2]⟩)
     · rw [_k] at hw ⊢;rw [← c i] at hw;exact (b _ _).mp (by simpa [t2] using hw)
     · rw [_k] at hw ⊢;rw [← c i];exact (b _ _).mpr hw
   change (_w x2 i.succ.succ).card=oL x1 i.succ;rw [a8];exact _m x1 i.succ
 have a9:fullCycleType x2=(p+1)::ₘq::ₘMultiset.replicate (s+1) 1:=by rw [ar,a7,replicate_succ];simp only [← singleton_add];abel
 have aa:fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+2}:=by
   have h2:=as;rw [ae] at h2
   have h3:(fullCycleType y2+{oL y a})+{oL y a+1} =
       (fullCycleType y+{oL y a+2})+{oL y a+1}:=by
     calc (fullCycleType y2+{oL y a})+{oL y a+1}
        = (fullCycleType y2+{oL y a+1})+{oL y a}:=by abel
       _=(fullCycleType y1+{oL y a+2})+{oL y a}:=by rw [h2]
       _=(fullCycleType y1+{oL y a})+{oL y a+2}:=by abel
       _=(fullCycleType y+{oL y a+1})+{oL y a+2}:=by rw [ao]
       _=(fullCycleType y+{oL y a+2})+{oL y a+1}:=by abel
   exact add_right_cancel h3
 have ab:fullCycleType z2=Multiset.replicate ((d+2) / 2) 2:=by
   have h2:=au;rw [af,ap,ay] at h2
   have h3:fullCycleType z2+{1}=(2::ₘMultiset.replicate (d / 2) 2)+{1}:=by rw [h2];simp only [← singleton_add];abel
   have h4:=add_right_cancel h3
   have ak:(d+2) / 2=d / 2+1:=by omega
   rw [ak,replicate_succ];exact h4
 refine ⟨x2,y2,z2,ag,aq,a9,aa,ab,
   by rw [l,a2],by rw [l,a3],
   fun hc=>aj ((f fp fq).mp hc),?_,?_,?_,?_⟩
 · intro e
   by_cases a1:y.SameCycle a e
   · simp only [a1,↓reduceIte];have h1:oL y1 e.succ=oL y e+1:=(m e a1).1;have al:y1.SameCycle 0 e.succ:=t.symm.trans (m e a1).2;have h2:oL y2 e.succ.succ=oL y1 e.succ+1:=(a5 e.succ al).1;omega
   · simp only [a1,↓reduceIte];have h1:oL y1 e.succ=oL y e:=(g e a1).1;have ac:¬ y1.SameCycle 0 e.succ:=fun hc=>(g e a1).2 (t.trans hc);have h2:oL y2 e.succ.succ=oL y1 e.succ:=(a0 e.succ ac).1;omega
 · intro e1 e2;simp only [y2,t2,_K,y1,_o]
 · intro e ah
   by_cases hea:e=a
   · subst hea
     have r:y2 e.succ.succ=0:=by simp only [y2,t2,y1,mul_apply,swap_apply_left,_x,_p]
     rw [r,← show t2 (0:Fin (d+1)).succ=0 from swap_apply_left _ _,← c fp, b,_g]
     exact o
   · have a4:y1 e.succ=(y e).succ:=by simp [y1,_p,swap_apply_of_ne_of_ne (fun h=>hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
     have r:y2 e.succ.succ=(y e).succ.succ:=by simp [y2,_p,a4,c]
     rw [r];exact (f (y e) fp).mpr ah
 · intro e ah;have hea:e≠ a:=fun h=>aj (a6.symm.trans (h ▸ ah))
   have a4:y1 e.succ=(y e).succ:=by simp [y1,_p,swap_apply_of_ne_of_ne (fun h=>hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
   have r:y2 e.succ.succ=(y e).succ.succ:=by simp [y2,_p,a4,c]
   rw [r];exact (f (y e) fq).mpr ah
private lemma _bC {d p q s:ℕ} {x y z:Perm (Fin d)} {fp fq a:Fin d} (ad:x*y*z=1) (ap:Transitive x y z) (aq:fullCycleType x=p::ₘq::ₘMultiset.replicate s 1) (ar:fullCycleType z=Multiset.replicate (d / 2) 2) (ao:oL x fp=p) (as:oL x fq=q) (ab:¬ x.SameCycle fp fq) (v:x.SameCycle (y a) fp):∃ (x2 y2 z2:Perm (Fin (d+2))), x2*y2*z2=1∧Transitive x2 y2 z2∧fullCycleType x2=(p+2)::ₘq::ₘMultiset.replicate s 1∧fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+1}+{1}∧fullCycleType z2=Multiset.replicate ((d+2) / 2) 2∧oL x2 fp.succ.succ=p+2∧oL x2 fq.succ.succ=q∧¬ x2.SameCycle fp.succ.succ fq.succ.succ∧oL y2 0=1∧x2.SameCycle (y2 0) fp.succ.succ∧(∀ e:Fin d,¬ y2.SameCycle 0 e.succ.succ)∧(∀ e:Fin d,oL y2 e.succ.succ=if y.SameCycle a e then oL y e+1 else oL y e)∧(∀ e1 e2:Fin d,y2.SameCycle e1.succ.succ e2.succ.succ↔y.SameCycle e1 e2)∧(∀ e:Fin d,x.SameCycle (y e) fp→ x2.SameCycle (y2 e.succ.succ) fp.succ.succ)∧(∀ e:Fin d,x.SameCycle (y e) fq→ x2.SameCycle (y2 e.succ.succ) fq.succ.succ):=by
 rcases _bB ad ap a with ⟨a7,ag,ah,ai,aj,_,a8,_, l,t,_⟩
 let x1:=_f x*swap (y a).succ (0:Fin (d+1));let y1:=_f y*swap a.succ (0:Fin (d+1));let z1:=_f z
 have b:∀ i j:Fin d,x1.SameCycle i.succ j.succ↔x.SameCycle i j :=
   fun i j=>_o x (y a) i j
 have m:x1.SameCycle 0 fp.succ:=by
   have h1:x1.SameCycle (y a).succ 0 :=
     (_l (_f x) (_b x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((b (y a) fp).mpr v)
 have n:oL x1 fp.succ=p+1:=by
   have u:x1.SameCycle (y a).succ fp.succ:=(b (y a) fp).mpr v
   rw [← _a u,_N (_f x) (_b x (y a)), _m,_C,_a v,ao]
 have w:oL x1 fq.succ=q:=by
   have ae:¬ (_f x).SameCycle (y a).succ fq.succ:=fun hc =>
     ab (v.symm.trans ((_g x (y a) fq).mp hc))
   rw [_U (_f x) ae (fun hc=>_b x fq hc.symm), _m,as]
 have a3:fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=ah;rw [_a v,ao,aq] at h1
   have h2:fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have k:y1 0=(y a).succ:=by simp [y1,_p]
 have c:x1.SameCycle (y1 0) fp.succ:=by rw [k];exact (b (y a) fp).mpr v
 rcases _b7 a7 ag (0:Fin (d+1)) with ⟨a9,ak,al,am,an,aa,_,_,_,_,g⟩;let x2:=_f x1*swap (y1 0).succ (0:Fin (d+2));let y2:=_f y1;let z2:=swap (0:Fin (d+1)).succ (0:Fin (d+2))*_f z1
 have f:∀ i j:Fin (d+1),x2.SameCycle i.succ j.succ↔x1.SameCycle i j :=
   fun i j=>_o x1 (y1 0) i j
 have o:x2.SameCycle 0 fp.succ.succ:=by
   have h1:x2.SameCycle (y1 0).succ 0 :=
     (_l (_f x1) (_b x1 (y1 0)) 0).mpr (Or.inr (SameCycle.refl _ 0))
   exact h1.symm.trans ((f (y1 0) fp.succ).mpr c)
 have a0:oL x2 fp.succ.succ=p+2:=by
   have u:x2.SameCycle (y1 0).succ fp.succ.succ:=(f (y1 0) fp.succ).mpr c
   rw [← _a u,_N (_f x1) (_b x1 (y1 0)), _m,_C,_a c,n]
 have a1:oL x2 fq.succ.succ=q:=by
   have ae:¬ (_f x1).SameCycle (y1 0).succ fq.succ.succ:=fun hc =>
     ab ((b fp fq).mp (c.symm.trans ((_g x1 (y1 0) fq.succ).mp hc)))
   rw [_U (_f x1) ae (fun hc=>_b x1 fq.succ hc.symm), _m,w]
 have a4:fullCycleType x2=(p+2)::ₘq::ₘMultiset.replicate s 1:=by
   have h1:=al;rw [_a c,n,a3] at h1
   have h2:fullCycleType x2+{p+1}=((p+2)::ₘq::ₘMultiset.replicate s 1)+{p+1}:=by rw [h1];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have a5:fullCycleType y2+{oL y a}=fullCycleType y+{oL y a+1}+{1}:=by rw [am,add_right_comm,ai]
 have a6:fullCycleType z2=Multiset.replicate ((d+2) / 2) 2:=by
   have h1:=an;rw [a8,aj,ar] at h1
   have h2:fullCycleType z2+{1}=(2::ₘMultiset.replicate (d / 2) 2)+{1}:=by rw [h1];simp only [← singleton_add];abel
   have h3:=add_right_cancel h2
   have af:(d+2) / 2=d / 2+1:=by omega
   rw [af,replicate_succ];exact h3
 refine ⟨x2,y2,z2,a9,ak,a4,a5,a6,a0,a1,
   fun hc=>ab ((b fp fq).mp ((f fp.succ fq.succ).mp hc)),
   aa,by simpa [y2,_x] using o,
   fun e hc=>_b y1 e.succ hc.symm,?_,?_,?_,?_⟩
 · intro e;rw [(g e.succ).1]
   by_cases u:y.SameCycle a e
   · simp only [u,↓reduceIte];exact (t e u).1
   · simp only [u,↓reduceIte];exact (l e u).1
 · intro e1 e2;rw [(g e1.succ).2 e2.succ];exact _o y a e1 e2
 · intro e ac
   by_cases hea:e=a
   · subst hea
     have r:y2 e.succ.succ=(0:Fin (d+1)).succ:=by simp only [y2,y1,mul_apply,_p,swap_apply_left,_x]
     rw [r];exact (f 0 fp.succ).mpr m
   · have a2:y1 e.succ=(y e).succ:=by simp [y1,_p,swap_apply_of_ne_of_ne (fun h=>hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
     have r:y2 e.succ.succ=(y e).succ.succ:=by simp [y2,_p,a2]
     rw [r];exact (f (y e).succ fp.succ).mpr ((b (y e) fp).mpr ac)
 · intro e ac;have hea:e≠ a:=fun h=>ab (v.symm.trans (h ▸ ac))
   have a2:y1 e.succ=(y e).succ:=by simp [y1,_p,swap_apply_of_ne_of_ne (fun h=>hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero e)]
   have r:y2 e.succ.succ=(y e).succ.succ:=by simp [y2,_p,a2]
   rw [r];exact (f (y e).succ fq.succ).mpr ((b (y e) fq).mpr ac)
private lemma _n.add_loop_C {d p q s w:ℕ} {bC bP bQ:List ℕ} (h:_n d p q s (w :: bC) bP bQ):_n (d+2) (p+1) q (s+1) ((w+2) :: bC) bP bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,a1,af,ag,ah,ai,hd2, aj,ak,al,a2,am,an,a3,a4,ao,ap⟩
 rcases uC with _|⟨u0,uC'⟩
 · simp at a2
 simp only [map_cons,List.cons.injEq] at a2;rcases a2 with ⟨ae,hmC'⟩
 rcases (a4 u0 (by simp)).1 with ⟨a,a5,aq⟩
 have v:oL y a=w:=by rw [← _a a5];exact ae
 rcases _bY a1 af ag ai aj ak al aq with
   ⟨x2,y2,z2,n,a6,a7,o,a8,a9,aa,ab,j,f,r,t⟩
 let s2:Fin d→ Fin (d+2):=fun i=>i.succ.succ
 have g:∀ e ∈ uC' ++ uP ++ uQ,¬ y.SameCycle a e:=by simp only [List.cons_append,pairwise_cons] at a3;intro e he hc;exact a3.1 e he (a5.trans hc)
 have m:fullCycleType y2=((((w+2) :: bC) ++ bP ++ bQ:List ℕ):Multiset ℕ):=by
   rw [v,ah] at o
   have h2:fullCycleType y2+{w}=((((w+2) :: bC) ++ bP ++ bQ:List ℕ):Multiset ℕ)+{w}:=by rw [o];simp only [List.cons_append,_a0,← singleton_add];abel
   exact add_right_cancel h2
 have c:∀ {u:List (Fin d)} {b:List ℕ},
    (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→(u.map s2).map (oL y2)=b:=by
   intro u b a0 hm;rw [map_map,← hm];refine map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,j e,a0 e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,(u0 :: uC').map s2,uP.map s2,uQ.map s2,
   n,a6,a7,m,a8,by omega,a9,aa,ab,?_,?_,?_,?_,?_,?_,?_⟩
 · simp only [map_cons,s2,j u0,a5.symm,↓reduceIte,ae,List.cons.injEq,true_and]
   exact c (fun e he=>g e (by simp [he])) hmC'
 · exact c (fun e he=>g e (by simp [he])) am
 · exact c (fun e he=>g e (by simp [he])) an
 · rw [← map_append,← map_append,pairwise_map];exact a3.imp (fun {e1 e2} a0 hsc=>a0 ((f e1 e2).mp hsc))
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (a4 i hi).1 with ⟨e1,k,l⟩;rcases (a4 i hi).2 with ⟨e2,ac,ad⟩
   exact ⟨⟨s2 e1,(f i e1).mpr k,r e1 l⟩, ⟨s2 e2,(f i e2).mpr ac,t e2 ad⟩⟩
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases ao i hi with ⟨e1,k,l⟩;exact ⟨s2 e1,(f i e1).mpr k,r e1 l⟩
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases ap i hi with ⟨e1,k,l⟩;exact ⟨s2 e1,(f i e1).mpr k,t e1 l⟩
private lemma _n.add_loop_P {d p q s w:ℕ} {bC bP bQ:List ℕ} (h:_n d p q s bC (w :: bP) bQ):_n (d+2) (p+1) q (s+1) bC ((w+2) :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,a3,ai,aj,ak,al,hd2, am,an,ao,ap,a4,aq,ae,af,ag,ar⟩
 rcases uP with _|⟨u0,uP'⟩
 · simp at a4
 simp only [map_cons,List.cons.injEq] at a4;rcases a4 with ⟨ah,hmP'⟩
 rcases ag u0 (by simp) with ⟨a,a5,as⟩
 have a1:oL y a=w:=by rw [← _a a5];exact ah
 rcases _bY a3 ai aj al am an ao as with
   ⟨x2,y2,z2,r,a6,a7,t,a8,a9,aa,ab,k,f,v,a0⟩
 let s2:Fin d→ Fin (d+2):=fun i=>i.succ.succ
 have j:(u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2=>¬ y.SameCycle e1 e2):=by
   have n:(uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)):=by have h1:(uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP')):=perm_middle;exact h1.append_right uQ
   exact (n.pairwise_iff (fun {_ _} h h'=>h h'.symm)).mp ae
 have g:∀ e ∈ uC ++ uP' ++ uQ,¬ y.SameCycle a e:=by rw [pairwise_cons] at j;intro e he hc;exact j.1 e he (a5.trans hc)
 have o:fullCycleType y2=((bC ++ ((w+2) :: bP) ++ bQ:List ℕ):Multiset ℕ):=by
   rw [a1,ak] at t
   have h2:fullCycleType y2+{w}=((bC ++ ((w+2) :: bP) ++ bQ:List ℕ):Multiset ℕ)+{w}:=by rw [t];simp only [← coe_add,_a0,← singleton_add];abel
   exact add_right_cancel h2
 have c:∀ {u:List (Fin d)} {b:List ℕ},
    (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→(u.map s2).map (oL y2)=b:=by
   intro u b a2 hm;rw [map_map,← hm];refine map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,k e,a2 e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,uC.map s2,(u0 :: uP').map s2,uQ.map s2,
   r,a6,a7,o,a8,by omega,a9,aa,ab,?_,?_,?_,?_,?_,?_,?_⟩
 · exact c (fun e he=>g e (by simp [he])) ap
 · simp only [map_cons,s2,k u0,a5.symm,↓reduceIte,ah,List.cons.injEq,true_and]
   exact c (fun e he=>g e (by simp [he])) hmP'
 · exact c (fun e he=>g e (by simp [he])) aq
 · rw [← map_append,← map_append,pairwise_map];exact ae.imp (fun {e1 e2} a2 hsc=>a2 ((f e1 e2).mp hsc))
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (af i hi).1 with ⟨e1,l,m⟩;rcases (af i hi).2 with ⟨e2,ac,ad⟩
   exact ⟨⟨s2 e1,(f i e1).mpr l,v e1 m⟩, ⟨s2 e2,(f i e2).mpr ac,a0 e2 ad⟩⟩
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases ag i hi with ⟨e1,l,m⟩;exact ⟨s2 e1,(f i e1).mpr l,v e1 m⟩
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases ar i hi with ⟨e1,l,m⟩;exact ⟨s2 e1,(f i e1).mpr l,a0 e1 m⟩
private lemma _n.add_pendant_C {d p q s w:ℕ} {bC bP bQ:List ℕ} (h:_n d p q s (w :: bC) bP bQ):_n (d+2) (p+2) q s ((w+1) :: bC) (1 :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,a5,aj,ak,al,am,hd2, an,ao,ap,a6,aq,ar,a7,a8,as,au⟩
 rcases uC with _|⟨u0,uC'⟩
 · simp at a6
 simp only [map_cons,List.cons.injEq] at a6;rcases a6 with ⟨ai,hmC'⟩
 rcases (a8 u0 (by simp)).1 with ⟨a,a9,av⟩
 have a3:oL y a=w:=by rw [← _a a9];exact ai
 rcases _bC a5 aj ak am an ao ap av with
   ⟨x2,y2,z2,r,aa,ab,t,ac,ad,ae,af,v,a0,m, j,f,a1,a2⟩
 let s2:Fin d→ Fin (d+2):=fun i=>i.succ.succ
 have g:∀ e ∈ uC' ++ uP ++ uQ,¬ y.SameCycle a e:=by simp only [List.cons_append,pairwise_cons] at a7;intro e he hc;exact a7.1 e he (a9.trans hc)
 have n:fullCycleType y2=((((w+1) :: bC) ++ (1 :: bP) ++ bQ:List ℕ):Multiset ℕ):=by
   rw [a3,al] at t
   have h2:fullCycleType y2+{w}=((((w+1) :: bC) ++ (1 :: bP) ++ bQ:List ℕ):Multiset ℕ)+{w}:=by rw [t];simp only [← coe_add,_a0,← singleton_add];abel
   exact add_right_cancel h2
 have c:∀ {u:List (Fin d)} {b:List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→(u.map s2).map (oL y2)=b:=by
   intro u b a4 hm;rw [map_map,← hm];refine map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,j e,a4 e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,(u0 :: uC').map s2,0 :: uP.map s2,uQ.map s2,
   r,aa,ab,n,ac,by omega,ad,ae,af,?_,?_,?_,?_,?_,?_,?_⟩
 · simp only [map_cons,s2,j u0,a9.symm,↓reduceIte,ai,List.cons.injEq,true_and]
   exact c (fun e he=>g e (by simp [he])) hmC'
 · simp only [map_cons,v,List.cons.injEq,true_and]
   exact c (fun e he=>g e (by simp [he])) aq
 · exact c (fun e he=>g e (by simp [he])) ar
 · have o:(((u0 :: uC').map s2) ++ (0 :: uP.map s2) ++ uQ.map s2).Perm
      (0 :: (((u0 :: uC') ++ uP ++ uQ).map s2)):=by
     have h1:(((u0 :: uC').map s2) ++ (0 :: uP.map s2)).Perm (0 :: (((u0 :: uC').map s2) ++ uP.map s2)) :=
      perm_middle
     simpa [map_append] using h1.append_right (uQ.map s2)
   rw [o.pairwise_iff (fun {_ _} h h'=>h h'.symm),pairwise_cons]
   refine ⟨by intro w hw;rcases mem_map.mp hw with ⟨i,_,rfl⟩;exact m i,?_⟩
   rw [pairwise_map];exact a7.imp (fun {e1 e2} a4 hsc=>a4 ((f e1 e2).mp hsc))
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (a8 i hi).1 with ⟨e1,k,l⟩;rcases (a8 i hi).2 with ⟨e2,ag,ah⟩
   exact ⟨⟨s2 e1,(f i e1).mpr k,a1 e1 l⟩, ⟨s2 e2,(f i e2).mpr ag,a2 e2 ah⟩⟩
 · intro u hu;rcases List.mem_cons.mp hu with rfl|hu'
   · exact ⟨0,SameCycle.refl _ 0,a0⟩
   · rcases mem_map.mp hu' with ⟨i,hi,rfl⟩;rcases as i hi with ⟨e1,k,l⟩;exact ⟨s2 e1,(f i e1).mpr k,a1 e1 l⟩
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases au i hi with ⟨e1,k,l⟩;exact ⟨s2 e1,(f i e1).mpr k,a2 e1 l⟩
private lemma _n.add_pendant_P {d p q s w:ℕ} {bC bP bQ:List ℕ} (h:_n d p q s bC (w :: bP) bQ):_n (d+2) (p+2) q s bC (1 :: (w+1) :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,a6,al,am,an,ao,hd2, ap,aq,ar,as,a7,au,ah,ai,aj,av⟩
 rcases uP with _|⟨u0,uP'⟩
 · simp at a7
 simp only [map_cons,List.cons.injEq] at a7;rcases a7 with ⟨ak,hmP'⟩
 rcases aj u0 (by simp) with ⟨a,a8,aw⟩
 have a4:oL y a=w:=by rw [← _a a8];exact ak
 rcases _bC a6 al am ao ap aq ar aw with
   ⟨x2,y2,z2,t,a9,aa,v,ab,ac,ad,ae,a0,a1,o, l,f,a2,a3⟩
 let s2:Fin d→ Fin (d+2):=fun i=>i.succ.succ
 have j:(u0 :: (uC ++ uP' ++ uQ)).Pairwise (fun e1 e2=>¬ y.SameCycle e1 e2):=by
   have k:(uC ++ (u0 :: uP') ++ uQ).Perm (u0 :: (uC ++ uP' ++ uQ)) :=
     (perm_middle:(uC ++ (u0 :: uP')).Perm (u0 :: (uC ++ uP'))).append_right uQ
   exact (k.pairwise_iff (fun {_ _} h h'=>h h'.symm)).mp ah
 have g:∀ e ∈ uC ++ uP' ++ uQ,¬ y.SameCycle a e:=by rw [pairwise_cons] at j;intro e he hc;exact j.1 e he (a8.trans hc)
 have r:fullCycleType y2=((bC ++ (1 :: (w+1) :: bP) ++ bQ:List ℕ):Multiset ℕ):=by
   rw [a4,an] at v
   have h2:fullCycleType y2+{w}=((bC ++ (1 :: (w+1) :: bP) ++ bQ:List ℕ):Multiset ℕ)+{w}:=by rw [v];simp only [← coe_add,_a0,← singleton_add];abel
   exact add_right_cancel h2
 have c:∀ {u:List (Fin d)} {b:List ℕ},
     (∀ e ∈ u,¬ y.SameCycle a e)→ u.map (oL y)=b→(u.map s2).map (oL y2)=b:=by
   intro u b a5 hm;rw [map_map,← hm];refine map_congr_left fun e he => ?_;simp only [Function.comp_def,s2,l e,a5 e he,↓reduceIte]
 refine ⟨x2,y2,z2,fp.succ.succ,fq.succ.succ,uC.map s2,0 :: (u0 :: uP').map s2,uQ.map s2,
   t,a9,aa,r,ab,by omega,ac,ad,ae,?_,?_,?_,?_,?_,?_,?_⟩
 · exact c (fun e he=>g e (by simp [he])) as
 · simp only [map_cons,a0,s2,l u0,a8.symm,↓reduceIte,ak,List.cons.injEq,true_and]
   exact c (fun e he=>g e (by simp [he])) hmP'
 · exact c (fun e he=>g e (by simp [he])) au
 · have k:(uC.map s2 ++ (0 :: (u0 :: uP').map s2) ++ uQ.map s2).Perm
      (0 :: ((uC ++ (u0 :: uP') ++ uQ).map s2)):=by
     have h1:(uC.map s2 ++ (0 :: (u0 :: uP').map s2)).Perm (0 :: (uC.map s2 ++ (u0 :: uP').map s2)) :=
      perm_middle
     rw [map_append,map_append];exact h1.append_right (uQ.map s2)
   rw [k.pairwise_iff (fun {_ _} h h'=>h h'.symm),pairwise_cons]
   refine ⟨by intro w hw;rcases mem_map.mp hw with ⟨i,_,rfl⟩;exact o i,?_⟩
   rw [pairwise_map];exact ah.imp (fun {e1 e2} a5 hsc=>a5 ((f e1 e2).mp hsc))
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases (ai i hi).1 with ⟨e1,m,n⟩;rcases (ai i hi).2 with ⟨e2,af,ag⟩
   exact ⟨⟨s2 e1,(f i e1).mpr m,a2 e1 n⟩, ⟨s2 e2,(f i e2).mpr af,a3 e2 ag⟩⟩
 · intro u hu;rcases List.mem_cons.mp hu with rfl|hu'
   · exact ⟨0,SameCycle.refl _ 0,a1⟩
   · rcases mem_map.mp hu' with ⟨i,hi,rfl⟩;rcases aj i hi with ⟨e1,m,n⟩;exact ⟨s2 e1,(f i e1).mpr m,a2 e1 n⟩
 · intro u hu;rcases mem_map.mp hu with ⟨i,hi,rfl⟩;rcases av i hi with ⟨e1,m,n⟩;exact ⟨s2 e1,(f i e1).mpr m,a3 e1 n⟩
private lemma _n.add_loops_C_head (m:ℕ) {d p q s w:ℕ} {bC bP bQ:List ℕ} (h:_n d p q s (w :: bC) bP bQ):_n (d+2*m) (p+m) q (s+m) ((w+2*m) :: bC) bP bQ:=by
 induction m generalizing d p s w with
 | zero=>simpa using h
 | succ m ih =>
  have h2:=ih h.add_loop_C
  have hd:d+2+2*m=d+2*(m+1):=by omega
  have hp:p+1+m=p+(m+1):=by omega
  have hs:s+1+m=s+(m+1):=by omega
  have hw:w+2+2*m=w+2*(m+1):=by omega
  rw [hd,hp,hs,hw] at h2;exact h2
private lemma _n.add_loops_C_aux {bC0 bC:List ℕ} (c:List.Forall₂ (fun a b=>∃ m,b=a+2*m) bC0 bC):∀ {d p q s:ℕ} {pre bP bQ:List ℕ}, _n d p q s (bC0 ++ pre) bP bQ→∃ lp,bC.sum=bC0.sum+2*lp∧_n (d+2*lp) (p+lp) q (s+lp) (bC ++ pre) bP bQ:=by
 induction c with
 | nil =>
  intro d p q s pre bP bQ h
  exact ⟨0,by simp,by simpa using h⟩
 | @cons a b l1 l2 hhead _ ih =>
  intro d p q s pre bP bQ h;rcases hhead with ⟨m,rfl⟩
  have h1:_n (d+2*m) (p+m) q (s+m) ((a+2*m) :: (l1 ++ pre)) bP bQ :=
   h.add_loops_C_head m
  have h2:_n (d+2*m) (p+m) q (s+m) (l1 ++ ((a+2*m) :: pre)) bP bQ :=
   h1.perm perm_middle.symm (List.Perm.refl _) (List.Perm.refl _)
  rcases ih h2 with ⟨lp',hsum',h3⟩
  have h4:_n (d+2*m+2*lp') (p+m+lp') q (s+m+lp')
    (((a+2*m) :: l2) ++ pre) bP bQ :=
   h3.perm perm_middle (List.Perm.refl _) (List.Perm.refl _)
  refine ⟨m+lp',by simp only [List.sum_cons];omega,?_⟩
  have hd:d+2*m+2*lp'=d+2*(m+lp'):=by omega
  have hp:p+m+lp'=p+(m+lp'):=by omega
  have hs:s+m+lp'=s+(m+lp'):=by omega
  rw [hd,hp,hs] at h4;exact h4
private lemma _n.add_loops_C {d p q s:ℕ} {bC0 bC bP bQ:List ℕ} (c:List.Forall₂ (fun a b=>∃ m,b=a+2*m) bC0 bC) (h:_n d p q s bC0 bP bQ):_n (d+2*((bC.sum - bC0.sum) / 2)) (p+(bC.sum - bC0.sum) / 2) q (s+(bC.sum - bC0.sum) / 2) bC bP bQ:=by
 rcases _n.add_loops_C_aux c (pre:=[]) (by simpa using h) with ⟨lp,hsum,h1⟩
 have e:(bC.sum - bC0.sum) / 2=lp:=by omega
 rw [e];simpa using h1
private lemma _n.add_loops_P_head (m:ℕ) {d p q s w:ℕ} {bC bP bQ:List ℕ} (h:_n d p q s bC (w :: bP) bQ):_n (d+2*m) (p+m) q (s+m) bC ((w+2*m) :: bP) bQ:=by
 induction m generalizing d p s w with
 | zero=>simpa using h
 | succ m ih =>
  have h2:=ih h.add_loop_P
  have hd:d+2+2*m=d+2*(m+1):=by omega
  have hp:p+1+m=p+(m+1):=by omega
  have hs:s+1+m=s+(m+1):=by omega
  have hw:w+2+2*m=w+2*(m+1):=by omega
  rw [hd,hp,hs,hw] at h2;exact h2
private lemma _n.add_loops_P_aux {bP0 bP:List ℕ} (c:List.Forall₂ (fun a b=>∃ m,b=a+2*m) bP0 bP):∀ {d p q s:ℕ} {pre bC bQ:List ℕ}, _n d p q s bC (bP0 ++ pre) bQ→∃ lp,bP.sum=bP0.sum+2*lp∧_n (d+2*lp) (p+lp) q (s+lp) bC (bP ++ pre) bQ:=by
 induction c with
 | nil =>
  intro d p q s pre bC bQ h
  exact ⟨0,by simp,by simpa using h⟩
 | @cons a b l1 l2 hhead _ ih =>
  intro d p q s pre bC bQ h;rcases hhead with ⟨m,rfl⟩
  have h1:_n (d+2*m) (p+m) q (s+m) bC ((a+2*m) :: (l1 ++ pre)) bQ :=
   h.add_loops_P_head m
  have h2:_n (d+2*m) (p+m) q (s+m) bC (l1 ++ ((a+2*m) :: pre)) bQ :=
   h1.perm (List.Perm.refl _) perm_middle.symm (List.Perm.refl _)
  rcases ih h2 with ⟨lp',hsum',h3⟩
  have h4:_n (d+2*m+2*lp') (p+m+lp') q (s+m+lp')
    bC (((a+2*m) :: l2) ++ pre) bQ :=
   h3.perm (List.Perm.refl _) perm_middle (List.Perm.refl _)
  refine ⟨m+lp',by simp only [List.sum_cons];omega,?_⟩
  have hd:d+2*m+2*lp'=d+2*(m+lp'):=by omega
  have hp:p+m+lp'=p+(m+lp'):=by omega
  have hs:s+m+lp'=s+(m+lp'):=by omega
  rw [hd,hp,hs] at h4;exact h4
private lemma _n.add_loops_P {d p q s:ℕ} {bC bP0 bP bQ:List ℕ} (c:List.Forall₂ (fun a b=>∃ m,b=a+2*m) bP0 bP) (h:_n d p q s bC bP0 bQ):_n (d+2*((bP.sum - bP0.sum) / 2)) (p+(bP.sum - bP0.sum) / 2) q (s+(bP.sum - bP0.sum) / 2) bC bP bQ:=by
 rcases _n.add_loops_P_aux c (pre:=[]) (by simpa using h) with ⟨lp,hsum,h1⟩
 have e:(bP.sum - bP0.sum) / 2=lp:=by omega
 rw [e];simpa using h1
private lemma _ab {L0 L1:List ℕ} (h:List.Forall₂ (· ≤ ·) L0 L1):L0.sum≤ L1.sum:=by
 induction h with
 | nil=>exact le_refl 0
 | cons hab _ ih=>simp only [List.sum_cons];omega
private lemma _aR {L0 L1:List ℕ} (h:List.Forall₂ (· ≤ ·) L0 L1) (a:L1.sum≤ L0.sum):L0=L1:=by
 induction h with
 | nil=>rfl
 | cons hab htail ih =>
  have hts:=_ab htail;simp only [List.sum_cons] at a
  congr 1
  · omega
  · exact ih (by omega)
private lemma _bi {L0 L1:List ℕ} (e:List.Forall₂ (· ≤ ·) L0 L1) (d:L0.sum< L1.sum):∃ (L1' rest:List ℕ) (w:ℕ), List.Forall₂ (· ≤ ·) L0 L1'∧L1'.sum+1=L1.sum∧L1'.Perm (w :: rest)∧L1.Perm ((w+1) :: rest):=by
 induction e with
 | nil=>simp at d
 | @cons a b t0 t1 hab htail ih =>
  by_cases c:a< b
  · refine ⟨(b - 1) :: t1,t1,b - 1,List.Forall₂.cons (by omega) htail,
     by simp only [List.sum_cons];omega,List.Perm.refl _,?_⟩
    rw [show b - 1+1=b by omega]
  · simp only [List.sum_cons] at d
    rcases ih (by omega) with ⟨t1',rest',w,hle',hsum',f,g⟩
    refine ⟨b :: t1',b :: rest',w,List.Forall₂.cons hab hle',
     by simp only [List.sum_cons];omega,
     (f.cons b).trans (List.Perm.swap w b rest'),
     (g.cons b).trans (List.Perm.swap (w+1) b rest')⟩
private lemma _aG {L:List ℕ} (h2:∀ x ∈ L,2≤ x):2*L.length≤ L.sum:=by
 induction L with
 | nil=>simp
 | cons x xs ih =>
  have hx:=h2 x (by simp)
  have hxs:=ih (fun y hy=>h2 y (by simp [hy]))
  simp only [length_cons,List.sum_cons];omega
private lemma _bJ {L:List ℕ} (a:∀ x ∈ L,1≤ x) (hlt:L.sum< 2*L.length):1 ∈ L:=by
 by_contra h1
 have h2:∀ x ∈ L,2≤ x:=fun x hx=>by
  have hge:=a x hx;have hne:x≠1:=fun h=>h1 (h ▸ hx);omega
 have:=_aG h2;omega
private lemma _br {L:List ℕ} (hlt:L.length< L.sum):∃ y ∈ L,2≤ y:=by
 by_contra hno
 have a:∀ x ∈ L,x≤1:=fun x hx=>by
  by_contra hx2
  exact hno ⟨x,hx,by omega⟩
 have b:∀ M:List ℕ,(∀ x ∈ M,x≤1)→ M.sum≤ M.length:=by
  intro M
  induction M with
  | nil=>intro _;simp
  | cons x xs ih =>
   intro hM
   have hx:=hM x (by simp)
   have hxs:=ih (fun y hy=>hM y (by simp [hy]))
   simp only [List.sum_cons,length_cons];omega
 have:=b L a;omega
private lemma _n.grow_tree_P {d p q s:ℕ} {bC0 bC1 bP0 bQ:List ℕ} (h:_n d p q s bC0 [] bQ) (ao:List.Forall₂ (· ≤ ·) bC0 bC1) (a3:∀ x ∈ bP0,1≤ x) (ae:(bC1.sum - bC0.sum)+(bP0.sum - bP0.length)=bP0.length) (af:bP0≠[]→ bC0.sum< bC1.sum):_n (d+2*bP0.length) (p+2*bP0.length) q s bC1 bP0 bQ:=by
 suffices key:∀ n:ℕ,∀ {bC1 bP0:List ℕ},
    bP0.length=n →
    List.Forall₂ (· ≤ ·) bC0 bC1 →
    (∀ x ∈ bP0,1≤ x) →
    (bC1.sum - bC0.sum)+(bP0.sum - bP0.length)=bP0.length →
    (bP0≠[]→ bC0.sum< bC1.sum) →
    _n (d+2*n) (p+2*n) q s bC1 bP0 bQ by
  exact key bP0.length rfl ao a3 ae af
 intro n
 induction n with
 | zero =>
  intro bC1 bP0 a0 u _ v _;have ap:bP0=[]:=List.eq_nil_of_length_eq_zero a0;subst ap
  have l:bC1.sum≤ bC0.sum:=by simp at v;omega
  have ag:bC0=bC1:=_aR u l;subst ag;simpa using h
 | succ k ih =>
  intro bC1 bP0 a0 u f v a8
  have aq:bP0≠[]:=fun h0=>by simp [h0] at a0
  have a4:bC0.sum< bC1.sum:=a8 aq;have a5:bP0.length≤ bP0.sum:=_as f
  have j:bP0.sum< 2*bP0.length:=by omega
  have z:1 ∈ bP0:=_bJ f j;rcases List.perm_cons_erase z with a9;set a:=bP0.erase 1
  have c:a.length=k:=by have:=a9.length_eq;simp only [length_cons] at this;omega
  have ab:bP0.sum=1+a.sum:=by have:=a9.sum_eq;simp only [List.sum_cons] at this;exact this
  have e:∀ x ∈ a,1≤ x:=fun x hx =>
    f x (a9.mem_iff.mpr (List.mem_cons_of_mem 1 hx))
  by_cases am:bP0.sum=bP0.length
  · rcases _bi u a4 with ⟨bC1',rest,w,aa,an,ak,al⟩;have ah:bC0.sum≤ bC1'.sum:=_ab aa
    have ai:=ih (bC1:=bC1') (bP0:=a) c aa e (by omega)
     (fun hne'=>by
       have aj:0< k:=by
        cases hbr:a with
        | nil=>exact absurd hbr hne'
        | cons _ _=>rw [hbr] at c;simp at c;omega
       omega)
    have a6:=ai.perm ak (List.Perm.refl _) (List.Perm.refl _);have g:=a6.add_pendant_C;have b:=g.perm al.symm a9.symm (List.Perm.refl _)
    have hd:d+2*k+2=d+2*(k+1):=by omega
    have hp:p+2*k+2=p+2*(k+1):=by omega
    rw [hd,hp] at b;exact b
  · have m:a.length< a.sum:=by omega
    rcases _br m with ⟨y,a1,hy2⟩;have ac:a.Perm (y :: a.erase y):=List.perm_cons_erase a1;set i:=a.erase y;set a2:=(y - 1) :: i
    have o:a2.length=k:=by have:=ac.length_eq;simp only [a2,length_cons] at this ⊢;omega
    have r:∀ x ∈ a2,1≤ x:=by
     intro x hx;rcases List.mem_cons.mp hx with rfl|hx'
     · omega
     · exact e x (ac.mem_iff.mpr (List.mem_cons_of_mem y hx'))
    have ad:a2.sum+1=a.sum:=by have:=ac.sum_eq;simp only [a2,List.sum_cons] at this ⊢;omega
    have ai:=ih (bC1:=bC1) (bP0:=a2) o u r (by omega) (fun _=>a4)
    have g:=ai.add_pendant_P
    have a7:y - 1+1=y:=by omega
    rw [a7] at g
    have t:(1 :: y :: i).Perm bP0 :=
     (ac.symm.cons 1).trans a9.symm
    have b:=g.perm (List.Perm.refl _) t (List.Perm.refl _)
    have hd:d+2*k+2=d+2*(k+1):=by omega
    have hp:p+2*k+2=p+2*(k+1):=by omega
    rw [hd,hp] at b;exact b
private lemma _bL {L:List ℕ} (b:∀ x ∈ L,1≤ x):(L.filter (fun x=>decide (Even x))).length≤ L.sum - L.length:=by
 induction L with
 | nil=>simp
 | cons x xs ih =>
  have hx:=b x (by simp)
  have a:∀ y ∈ xs,1≤ y:=fun y hy=>b y (by simp [hy])
  have c:=_as a;have hih:=ih a
  by_cases he:Even x
  · have hmod:x % 2=0:=Nat.even_iff.mp he;simp only [filter_cons,he,decide_true,↓reduceIte,length_cons,List.sum_cons];omega
  · simp only [filter_cons,he,decide_false,false_eq_true,↓reduceIte,
   length_cons,List.sum_cons];omega
private lemma _bZ {L:List ℕ} (j:∀ x ∈ L,1≤ x) {m:ℕ} (hm:2*m+(L.filter (fun x=>decide (Even x))).length≤ L.sum - L.length):∃ L0:List ℕ,(∀ x ∈ L0,1≤ x)∧List.Forall₂ (fun a b=>∃ k,b=a+2*k) L0 L∧L.sum=L0.sum+2*m:=by
 induction L generalizing m with
 | nil =>
  simp at hm
  exact ⟨[],by simp,List.Forall₂.nil,by simp [hm]⟩
 | cons x xs ih =>
  have hx:=j x (by simp)
  have c:∀ y ∈ xs,1≤ y:=fun y hy=>j y (by simp [hy])
  have l:=_as c;have g:=_bL c;let d:=(x - 1) / 2;let k:=min m d
  have f:2*d+(if Even x then 1 else 0)=x - 1:=by
    by_cases he:Even x
    · have n:x % 2=0:=Nat.even_iff.mp he;simp [he,d];omega
    · have n:x % 2≠0:=fun h=>he (Nat.even_iff.mpr h);simp [he,d];omega
  have p:2*(m - k)+(xs.filter (fun y=>decide (Even y))).length≤ xs.sum - xs.length:=by
    by_cases hmk:m≤ d
    · have:m - k=0:=by simp [k];omega
      rw [this];simpa using g
    · have i:k=d:=by simp [k];omega
      rw [i]
      by_cases he:Even x
      · simp only [filter_cons,he,decide_true,↓reduceIte,length_cons,List.sum_cons] at hm;simp only [he,↓reduceIte] at f;omega
      · simp only [filter_cons,he,decide_false,false_eq_true,↓reduceIte,
         length_cons,List.sum_cons] at hm
        simp only [he,↓reduceIte] at f;omega
  rcases ih c p with ⟨q,e,o,hsum⟩
  refine ⟨(x - 2*k) :: q,?_,List.Forall₂.cons ⟨k,by omega⟩ o,?_⟩
  · intro y hy;rcases List.mem_cons.mp hy with rfl|hy'
    · omega
    · exact e y hy'
  · simp only [List.sum_cons];omega
private lemma _bw {L:List ℕ} (h2:∀ x ∈ L,2≤ x):(L.filter (fun x=>decide (Odd x))).length≤ L.sum - 2*L.length:=by
 induction L with
 | nil=>simp
 | cons x xs ih =>
  have hx:=h2 x (by simp)
  have a:∀ y ∈ xs,2≤ y:=fun y hy=>h2 y (by simp [hy])
  have b:=_aG a;have hih:=ih a
  by_cases ho:Odd x
  · have hmod:x % 2=1:=Nat.odd_iff.mp ho;simp only [filter_cons,ho,decide_true,↓reduceIte,length_cons,List.sum_cons];omega
  · simp only [filter_cons,ho,decide_false,false_eq_true,↓reduceIte,
   length_cons,List.sum_cons];omega
private lemma _cH {L:List ℕ} (h2:∀ x ∈ L,2≤ x) {m:ℕ} (hm:2*m+(L.filter (fun x=>decide (Odd x))).length≤ L.sum - 2*L.length):∃ L0:List ℕ,(∀ x ∈ L0,2≤ x)∧List.Forall₂ (fun a b=>∃ k,b=a+2*k) L0 L∧L.sum=L0.sum+2*m:=by
 induction L generalizing m with
 | nil =>
  simp at hm
  exact ⟨[],by simp,List.Forall₂.nil,by simp [hm]⟩
 | cons x xs ih =>
  have hx:=h2 x (by simp)
  have d:∀ y ∈ xs,2≤ y:=fun y hy=>h2 y (by simp [hy])
  have j:=_aG d;have f:=_bw d;let c:=(x - 2) / 2;let k:=min m c
  have e:2*c+(if Odd x then 1 else 0)=x - 2:=by
    by_cases ho:Odd x
    · have l:x % 2=1:=Nat.odd_iff.mp ho;simp [ho,c];omega
    · have l:x % 2≠1:=fun h=>ho (Nat.odd_iff.mpr h);simp [ho,c];omega
  have o:2*(m - k)+(xs.filter (fun y=>decide (Odd y))).length≤ xs.sum - 2*xs.length:=by
    by_cases hmk:m≤ c
    · have:m - k=0:=by simp [k];omega
      rw [this];simpa using f
    · have g:k=c:=by simp [k];omega
      rw [g]
      by_cases ho:Odd x
      · simp only [filter_cons,ho,decide_true,↓reduceIte,length_cons,List.sum_cons] at hm;simp only [ho,↓reduceIte] at e;omega
      · simp only [filter_cons,ho,decide_false,false_eq_true,↓reduceIte,
         length_cons,List.sum_cons] at hm
        simp only [ho,↓reduceIte] at e;omega
  rcases ih d o with ⟨p,i,n,hsum⟩
  refine ⟨(x - 2*k) :: p,?_,List.Forall₂.cons ⟨k,by omega⟩ n,?_⟩
  · intro y hy;rcases List.mem_cons.mp hy with rfl|hy'
    · omega
    · exact i y hy'
  · simp only [List.sum_cons];omega
private lemma _b3 {L:List ℕ} {m:ℕ} (h:∀ x ∈ L,m≤ x):List.Forall₂ (· ≤ ·) (List.replicate L.length m) L:=by
 induction L with
 | nil=>exact List.Forall₂.nil
 | cons x xs ih =>
  rw [length_cons,List.replicate_succ]
  exact List.Forall₂.cons (h x (by simp)) (ih (fun y hy=>h y (by simp [hy])))
private lemma _cK {A B:List ℕ} (f:List.Forall₂ (· ≤ ·) A B):∀ {d1 d2:ℕ},B.sum - A.sum=d1+d2→∃ M:List ℕ,List.Forall₂ (· ≤ ·) A M∧List.Forall₂ (· ≤ ·) M B∧M.sum - A.sum=d1∧B.sum - M.sum=d2:=by
 induction f with
 | nil =>
  intro d1 d2 c;simp at c
  exact ⟨[],.nil,.nil,by simp;omega,by simp;omega⟩
 | @cons a b ta tb hab htail ih =>
  intro d1 d2 c;have hts:=_ab htail;simp only [List.sum_cons] at c;let t:=min d1 (b - a)
  rcases ih (d1:=d1 - t) (d2:=d2 - ((b - a) - t)) (by omega) with
   ⟨tm,d,e,h1,h2⟩
  have hts1:=_ab d;have hts2:=_ab e
  refine ⟨(a+t) :: tm,List.Forall₂.cons (by omega) d,
   List.Forall₂.cons (by omega) e,
   by simp only [List.sum_cons];omega,
   by simp only [List.sum_cons];omega⟩
private lemma _cx {A B:List ℕ} (h:List.Forall₂ (fun a b=>∃ k,b=a+2*k) A B):A.sum≤ B.sum:=by
 induction h with
 | nil=>exact le_refl 0
 | cons hk _ ih=>rcases hk with ⟨k,rfl⟩;simp only [List.sum_cons];omega
private lemma _cz {A B:List ℕ} (d:List.Forall₂ (fun a b=>∃ k,b=a+2*k) A B):∀ {m1 m2:ℕ},B.sum=A.sum+2*(m1+m2)→∃ M:List ℕ, List.Forall₂ (fun a b=>∃ k,b=a+2*k) A M∧List.Forall₂ (fun a b=>∃ k,b=a+2*k) M B∧M.sum=A.sum+2*m1∧B.sum=M.sum+2*m2:=by
 induction d with
 | nil =>
  intro m1 m2 c;simp at c
  exact ⟨[],.nil,.nil,by simp;omega,by simp;omega⟩
 | @cons a b ta tb hk htail ih =>
  intro m1 m2 c;rcases hk with ⟨k,rfl⟩;have hts:=_cx htail;simp only [List.sum_cons] at c;let t:=min m1 k
  rcases ih (m1:=m1 - t) (m2:=m2 - (k - t)) (by omega) with ⟨tm,e,f,h1,h2⟩
  refine ⟨(a+2*t) :: tm,
   List.Forall₂.cons ⟨t,rfl⟩ e,
   List.Forall₂.cons ⟨k - t,by omega⟩ f,
   by simp only [List.sum_cons];omega,
   by simp only [List.sum_cons];omega⟩
private lemma _cU {p q s lp lq dpP dpQ:ℕ} {C P Q:List ℕ} (as:C≠[]) (az:∀ x ∈ C,2≤ x) (b0:∀ x ∈ P,1≤ x) (b1:∀ x ∈ Q,1≤ x) (b2:lp+lq=s) (b3:p=C.length+2*P.length+lp) (b4:q=C.length+2*Q.length+lq) (f:P=[]→ dpP=0) (a:P≠[]→ dpP< P.length) (g:Q=[]→ dpQ=0) (b:Q≠[]→ dpQ< Q.length) (b5:(P.filter (fun x=>decide (Even x))).length≤ dpP) (b6:dpP≤ P.sum - P.length) (a4:Even (P.sum - P.length - dpP)) (b7:(P.sum - P.length - dpP) / 2≤ lp) (b8:(Q.filter (fun x=>decide (Even x))).length≤ dpQ) (b9:dpQ≤ Q.sum - Q.length) (a5:Even (Q.sum - Q.length - dpQ)) (ba:(Q.sum - Q.length - dpQ) / 2≤ lq) (au:(C.filter (fun x=>decide (Odd x))).length≤(P.length - dpP)+(Q.length - dpQ)) (ag:C.sum+P.sum+Q.sum=p+q+s):_n (p+q+s) p q s C P Q:=by
 have w:1≤ C.length:=by
  cases C with
  | nil=>exact absurd rfl as
  | cons _ _=>simp
 have ah:dpP≤ P.length:=by
  by_cases h0:P=[]
  · simp [h0,f h0]
  · have:=a h0;omega
 have ai:dpQ≤ Q.length:=by
  by_cases h0:Q=[]
  · simp [h0,g h0]
  · have:=b h0;omega
 have a1:P.length≤ P.sum:=_as b0;have a2:Q.length≤ Q.sum:=_as b1;have a3:2*C.length≤ C.sum:=_aG az;set a6:=(P.sum - P.length - dpP) / 2;set a7:=(Q.sum - Q.length - dpQ) / 2
 have aj:2*a6=P.sum - P.length - dpP:=by rcases a4 with ⟨k,hk⟩;simp only [a6];omega
 have ak:2*a7=Q.sum - Q.length - dpQ:=by rcases a5 with ⟨k,hk⟩;simp only [a7];omega
 set av:=lp - a6;set aw:=lq - a7
 rcases _bZ b0 (m:=a6) (by omega) with ⟨P0,ad,c,am⟩
 rcases _bZ b1 (m:=a7) (by omega) with ⟨Q0,ae,d,an⟩
 have l:P0.length=P.length:=c.length_eq;have n:Q0.length=Q.length:=d.length_eq
 rcases _cH az (m:=av+aw) (by omega) with ⟨C2,af,e,t⟩
 have o:C2.length=C.length:=e.length_eq
 rcases _cz e (m1:=av) (m2:=aw) t with
  ⟨C3,i,j,ao,ap⟩
 set C0:=List.replicate C.length 2
 have al:C0.sum=2*C.length:=by simp [C0,Nat.mul_comm]
 have r:List.Forall₂ (· ≤ ·) C0 C2:=by
  have:=_b3 af
  rwa [o] at this
 rcases _cK r (d1:=P.length - dpP) (d2:=Q.length - dpQ) (by omega) with
  ⟨C1,u,v,aq,ar⟩
 have h0:_n (2*C.length) C.length C.length 0 C0 [] [] :=
  _d0 C.length w
 have h1:_n (2*C.length+2*P0.length) (C.length+2*P0.length) C.length 0 C1 P0 [] :=
  h0.grow_tree_P u ad (by omega) (fun hne0=>by
    have ax:P≠[]:=fun h=>hne0 (List.eq_nil_of_length_eq_zero (by simp [l,h]))
    have:=a ax
    omega)
 have bb:=h1.swap_pq
 have bc:=bb.grow_tree_P v ae (by omega) (fun hne0=>by
  have ay:Q≠[]:=fun h=>hne0 (List.eq_nil_of_length_eq_zero (by simp [n,h]))
  have:=b ay
  omega)
 have h2:=bc.swap_pq;have h3:=h2.add_loops_P c;have h4:=h3.add_loops_C i;have bd:=h4.swap_pq;have be:=bd.add_loops_P d;have bf:=be.add_loops_C j;have h5:=bf.swap_pq
 have a8:(P.sum - P0.sum) / 2=a6:=by omega
 have a9:(C3.sum - C2.sum) / 2=av:=by omega
 have aa:(Q.sum - Q0.sum) / 2=a7:=by omega
 have ab:(C.sum - C3.sum) / 2=aw:=by omega
 have ac:2*C.length+2*P0.length+2*Q0.length +
    2*((P.sum - P0.sum) / 2)+2*((C3.sum - C2.sum) / 2) +
    2*((Q.sum - Q0.sum) / 2)+2*((C.sum - C3.sum) / 2)=p+q+s:=by omega
 have y:C.length+2*P0.length+(P.sum - P0.sum) / 2+(C3.sum - C2.sum) / 2=p:=by omega
 have z:C.length+2*Q0.length+(Q.sum - Q0.sum) / 2+(C.sum - C3.sum) / 2=q:=by omega
 have a0:0+(P.sum - P0.sum) / 2+(C3.sum - C2.sum) / 2 +
    (Q.sum - Q0.sum) / 2+(C.sum - C3.sum) / 2=s:=by omega
 rw [ac,y,z,a0] at h5;exact h5
private lemma _c6 {L:List ℕ} (b:∀ x ∈ L,1≤ x):2*(L.map (fun x=>(x - 1) / 2)).sum+L.length + (L.filter (fun x=>decide (Even x))).length=L.sum:=by
 induction L with
 | nil=>simp
 | cons a t ih =>
  have ha:1≤ a:=b a (by simp)
  have iht:=ih (fun x hx=>b x (by simp [hx]))
  simp only [map_cons,List.sum_cons,length_cons,filter_cons]
  by_cases he:Even a
  · simp only [decide_eq_true he,↓reduceIte,length_cons];rcases he with ⟨k,rfl⟩;omega
  · simp only [decide_eq_false he,false_eq_true,↓reduceIte];have ho:Odd a:=Nat.not_even_iff_odd.mp he;rcases ho with ⟨k,rfl⟩;omega
private lemma _be (L:List ℕ):(L.filter (fun x=>decide (Odd x))).length + (L.filter (fun x=>decide (Even x))).length=L.length:=by
 induction L with
 | nil=>simp
 | cons a t ih =>
  simp only [filter_cons,length_cons]
  by_cases he:Even a
  · have b:¬ Odd a:=not_odd_iff_even.mpr he;simp only [decide_eq_true he,decide_eq_false b,↓reduceIte,false_eq_true,length_cons];omega
  · have ho:Odd a:=Nat.not_even_iff_odd.mp he;simp only [decide_eq_false he,decide_eq_true ho,↓reduceIte,false_eq_true,length_cons];omega
private lemma _cM {p q s:ℕ} {C P Q:List ℕ} (i:C≠[]) (z:∀ x ∈ C,2≤ x) (n:∀ x ∈ P,1≤ x) (o:∀ x ∈ Q,1≤ x) (c:P≠[]→∃ x ∈ P,Odd x) (d:Q≠[]→∃ x ∈ Q,Odd x) (r:(P.map (fun x=>(x - 1) / 2)).sum+C.length+2*P.length≤ p) (t:(Q.map (fun x=>(x - 1) / 2)).sum+C.length+2*Q.length≤ q) (j:(C.filter (fun x=>decide (Odd x))).length≤(P.filter (fun x=>decide (Odd x))).length+(Q.filter (fun x=>decide (Odd x))).length) (e:2*(C.length+P.length+Q.length)+s=p+q) (b:C.sum+P.sum+Q.sum=p+q+s):_n (p+q+s) p q s C P Q:=by
 set lp:=p - C.length - 2*P.length;set lq:=q - C.length - 2*Q.length;set dpP:=(P.filter (fun x=>decide (Even x))).length;set dpQ:=(Q.filter (fun x=>decide (Even x))).length;have u:=_c6 n;have v:=_c6 o;have w:=_be P;have y:=_be Q
 have f:P≠[]→ dpP< P.length:=by
  intro l;rcases c l with ⟨x,hx,m⟩
  have k:0< (P.filter (fun a=>decide (Odd a))).length :=
   List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,decide_eq_true m⟩)
  omega
 have g:Q≠[]→ dpQ< Q.length:=by
  intro l;rcases d l with ⟨x,hx,m⟩
  have k:0< (Q.filter (fun a=>decide (Odd a))).length :=
   List.length_pos_of_mem (List.mem_filter.mpr ⟨hx,decide_eq_true m⟩)
  omega
 exact _cU (lp:=lp) (lq:=lq) (dpP:=dpP) (dpQ:=dpQ)
  i z n o (by omega) (by omega) (by omega)
  (fun h=>by simp [dpP,h]) f (fun h=>by simp [dpQ,h]) g
  le_rfl (by omega) ⟨(P.map (fun x=>(x - 1) / 2)).sum,by omega⟩ (by omega)
  le_rfl (by omega) ⟨(Q.map (fun x=>(x - 1) / 2)).sum,by omega⟩ (by omega)
  (by omega) b
private lemma _co {α : Type*} [DecidableEq α] {t : α} {L:List α} (ht:t ∈ L) :
  ∃ L',L.Perm (t :: L') :=
 ⟨L.erase t,List.perm_cons_erase ht⟩
private def _I (d p q s r:ℕ) (bC bP bQ:List ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (fp fq:Fin d) (uC uP uQ:List (Fin d)),
  x*y*z=1∧Transitive x y z ∧
  fullCycleType x=p::ₘq::ₘMultiset.replicate s 1 ∧
  fullCycleType y=((bC ++ bP ++ bQ:List ℕ):Multiset ℕ) ∧
  fullCycleType z=Multiset.replicate ((d - r) / 2) 2+Multiset.replicate r 1 ∧
  2*((d - r) / 2)+r=d ∧
  oL x fp=p∧oL x fq=q∧¬ x.SameCycle fp fq ∧
  uC.map (oL y)=bC∧uP.map (oL y)=bP∧uQ.map (oL y)=bQ ∧
  (uC ++ uP ++ uQ).Pairwise (fun a b=>¬ y.SameCycle a b) ∧
  (∀ u ∈ uC,(∃ a,y.SameCycle u a∧x.SameCycle (y a) fp)∧(∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)) ∧
  (∀ u ∈ uP,∃ a,y.SameCycle u a∧x.SameCycle (y a) fp) ∧
  (∀ u ∈ uQ,∃ a,y.SameCycle u a∧x.SameCycle (y a) fq)
private lemma _n.toLeaves {d p q s:ℕ} {bC bP bQ:List ℕ} (h:_n d p q s bC bP bQ):_I d p q s 0 bC bP bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,a,b,c,e,f,hd2, g,i,j,k,l,m,n,o,r,t⟩
 exact ⟨x,y,z,fp,fq,uC,uP,uQ,a,b,c,e,by simpa using f,by omega,
  g,i,j,k,l,m,n,o,r,t⟩
private lemma _I.swap_pq {d p q s r:ℕ} {bC bP bQ:List ℕ} (h:_I d p q s r bC bP bQ):_I d q p s r bC bQ bP:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,b,e,f,g,i,j, k,l,m,n,o,t,v,c,w,a0⟩
 refine ⟨x,y,z,fq,fp,uC,uQ,uP,b,e,?_,?_,i,j,l,k, fun h=>m h.symm,n,t,o,?_,fun u hu=>⟨(c u hu).2,(c u hu).1⟩,a0,w⟩
 · rw [f,cons_swap]
 · rw [g]
   have a:(bC ++ bP ++ bQ).Perm (bC ++ bQ ++ bP):=by rw [append_assoc,append_assoc];exact List.Perm.append_left bC List.perm_append_comm
   exact coe_eq_coe.mpr a
 · have a:(uC ++ uP ++ uQ).Perm (uC ++ uQ ++ uP):=by rw [append_assoc,append_assoc];exact List.Perm.append_left uC List.perm_append_comm
   exact (a.pairwise_iff (fun {_ _} h h'=>h h'.symm)).mp v
private lemma _I.perm {d p q s r:ℕ} {bC bC' bP bP' bQ bQ':List ℕ} (hC:bC.Perm bC') (hP:bP.Perm bP') (hQ:bQ.Perm bQ') (h:_I d p q s r bC bP bQ):_I d p q s r bC' bP' bQ':=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,e,g,i,j,k,m, n,o,t,v,w,a0,a1,a2,a3,a4⟩
 have c:∀ {b b':List ℕ},b.Perm b' →
    ∀ {u:List (Fin d)},u.map (oL y)=b→∃ u':List (Fin d),u.Perm u'∧u'.map (oL y)=b':=by
   intro b b' hp
   induction hp with
   | nil=>intro u hm;exact ⟨[],by cases u <;> simp_all,by simp⟩
   | cons a _ ih =>
    intro u hm
    cases u with
    | nil=>simp at hm
    | cons u0 us =>
     simp only [map_cons,List.cons.injEq] at hm;rcases ih hm.2 with ⟨us',hus',f⟩
     exact ⟨u0 :: us',hus'.cons u0,by simp [hm.1,f]⟩
   | swap a b l =>
    intro u hm
    cases u with
    | nil=>simp at hm
    | cons u0 us =>
     cases us with
     | nil=>simp at hm
     | cons u1 us' =>
      simp only [map_cons,List.cons.injEq] at hm
      exact ⟨u1 :: u0 :: us',List.Perm.swap u1 u0 us',by simp [hm.1,hm.2.1,hm.2.2]⟩
   | trans _ _ ih1 ih2 =>
    intro u hm;rcases ih1 hm with ⟨u1,a5,a6⟩;rcases ih2 a6 with ⟨u2,a7,a8⟩;exact ⟨u2,a5.trans a7,a8⟩
 rcases c hC v with ⟨uC',huC',hmC'⟩;rcases c hP w with ⟨uP',huP',hmP'⟩;rcases c hQ a0 with ⟨uQ',huQ',hmQ'⟩
 refine ⟨x,y,z,fp,fq,uC',uP',uQ',e,g,i,?_,k,m,n,o,t, hmC',hmP',hmQ',?_,fun u hu=>a2 u (huC'.symm.subset hu), fun u hu=>a3 u (huP'.symm.subset hu),fun u hu=>a4 u (huQ'.symm.subset hu)⟩
 · rw [j];exact coe_eq_coe.mpr ((hC.append hP).append hQ)
 · exact (((huC'.append huP').append huQ').pairwise_iff (fun {_ _} h h'=>h h'.symm)).mp a1
private lemma _bX {d p q s r:ℕ} {x y z:Perm (Fin d)} {fp fq a:Fin d} (a6:x*y*z=1) (af:Transitive x y z) (ag:fullCycleType x=p::ₘq::ₘMultiset.replicate s 1) (ah:fullCycleType z=Multiset.replicate ((d - r) / 2) 2+Multiset.replicate r 1) (hd2:2*((d - r) / 2)+r=d) (ae:oL x fp=p) (ai:oL x fq=q) (a7:¬ x.SameCycle fp fq) (v:x.SameCycle (y a) fp):∃ (x1 y1 z1:Perm (Fin (d+1))), x1*y1*z1=1∧Transitive x1 y1 z1∧fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1∧fullCycleType y1+{oL y a}=fullCycleType y+{oL y a+1}∧fullCycleType z1=Multiset.replicate (((d+1) - (r+1)) / 2) 2+Multiset.replicate (r+1) 1∧oL x1 fp.succ=p+1∧oL x1 fq.succ=q∧¬ x1.SameCycle fp.succ fq.succ∧(∀ e:Fin d,oL y1 e.succ=if y.SameCycle a e then oL y e+1 else oL y e)∧(∀ e1 e2:Fin d,y1.SameCycle e1.succ e2.succ↔y.SameCycle e1 e2)∧(∀ e:Fin d,x.SameCycle (y e) fp→ x1.SameCycle (y1 e.succ) fp.succ)∧(∀ e:Fin d,x.SameCycle (y e) fq→ x1.SameCycle (y1 e.succ) fq.succ):=by
 rcases _bB a6 af a with ⟨a2,aa,ab,ac,ad,a3,_,_,c,a4,_⟩;let x1:=_f x*swap (y a).succ (0:Fin (d+1));let y1:=_f y*swap a.succ (0:Fin (d+1));let z1:=_f z
 have b:∀ i j:Fin d,x1.SameCycle i.succ j.succ↔x.SameCycle i j :=
  fun i j=>_o x (y a) i j
 have f:∀ i j:Fin d,y1.SameCycle i.succ j.succ↔y.SameCycle i j :=
  fun i j=>_o y a i j
 have g:x1.SameCycle 0 fp.succ:=by
  have h1:x1.SameCycle (y a).succ 0 :=
    (_l (_f x) (_b x (y a)) 0).mpr (Or.inr (SameCycle.refl _ 0))
  exact h1.symm.trans ((b (y a) fp).mpr v)
 have l:oL x1 fp.succ=p+1:=by
  have m:x1.SameCycle (y a).succ fp.succ:=(b (y a) fp).mpr v
  rw [← _a m,_N (_f x) (_b x (y a)), _m,_C,_a v,ae]
 have n:oL x1 fq.succ=q:=by
  have aj:¬ (_f x).SameCycle (y a).succ fq.succ:=fun hc =>
    a7 (v.symm.trans ((_g x (y a) fq).mp hc))
  rw [_U (_f x) aj (fun hc=>_b x fq hc.symm), _m,ai]
 have w:fullCycleType x1=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
  have h1:=ab;rw [_a v,ae,ag] at h1
  have h2:fullCycleType x1+{p}=((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by rw [h1];simp only [← singleton_add];abel
  exact add_right_cancel h2
 have a0:fullCycleType z1 =
    Multiset.replicate (((d+1) - (r+1)) / 2) 2+Multiset.replicate (r+1) 1:=by
  rw [show (d+1) - (r+1)=d - r by omega,ad,ah,replicate_succ]
  simp only [← singleton_add];abel
 have o:∀ e:Fin d,oL y1 e.succ=if y.SameCycle a e then oL y e+1 else oL y e:=by
  intro e
  by_cases m:y.SameCycle a e
  · simp only [m,↓reduceIte];have a8:y1.SameCycle a.succ e.succ:=(f a e).mpr m
    have a9:y1.SameCycle a.succ 0 :=
     (_l (_f y) (_b y a) 0).mpr (Or.inr (SameCycle.refl _ 0))
    rw [← _a a8,_a a9,a3,_a m]
  · simp only [m,↓reduceIte];exact (c e m).1
 have t:∀ e:Fin d,x.SameCycle (y e) fp→ x1.SameCycle (y1 e.succ) fp.succ:=by
  intro e a5
  by_cases hea:e=a
  · subst hea
    have a1:y1 e.succ=0:=by change _f y (swap e.succ (0:Fin (d+1)) e.succ)=0;rw [swap_apply_left,_x]
    rw [a1];exact g
  · have k:y1 e.succ=(y e).succ:=by change _f y (swap a.succ (0:Fin (d+1)) e.succ)=(y e).succ;rw [swap_apply_of_ne_of_ne (fun h=>hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero _),_p]
    rw [k];exact (b (y e) fp).mpr a5
 have u:∀ e:Fin d,x.SameCycle (y e) fq→ x1.SameCycle (y1 e.succ) fq.succ:=by
  intro e a5;have hea:e≠ a:=fun h=>a7 (v.symm.trans (h ▸ a5))
  have k:y1 e.succ=(y e).succ:=by change _f y (swap a.succ (0:Fin (d+1)) e.succ)=(y e).succ;rw [swap_apply_of_ne_of_ne (fun h=>hea (Fin.succ_injective _ h)) (Fin.succ_ne_zero _),_p]
  rw [k];exact (b (y e) fq).mpr a5
 exact ⟨x1,y1,z1,a2,aa,w,ac,a0,l,n, fun hc=>a7 ((b fp fq).mp hc),o,f,t,u⟩
private lemma _I.add_leaf_C_p {d p q s r w:ℕ} {bC bP bQ:List ℕ} (h:_I d p q s r (w :: bC) bP bQ):_I (d+1) (p+1) q s (r+1) ((w+1) :: bC) bP bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,a7,aj,ak,al,am,an, ao,ap,aq,a2,ar,as,ai,a8,au,av⟩
 cases uC with
 | nil=>simp at a2
 | cons u0 us =>
  simp only [map_cons,List.cons.injEq] at a2;rcases (a8 u0 (List.mem_cons_self)).1 with ⟨a,a9,aw⟩
  rcases _bX a7 aj ak am an ao ap aq aw with
    ⟨x1,y1,z1,a3,aa,ab,a4,ac,ad,ae,af,g,f,j,k⟩
  have a5:oL y a=w:=by rw [← _a a9,a2.1]
  have a1:fullCycleType y1=((((w+1) :: bC) ++ bP ++ bQ:List ℕ):Multiset ℕ):=by
    rw [a5,al] at a4
    have h2:fullCycleType y1+{w}=((((w+1) :: bC) ++ bP ++ bQ:List ℕ):Multiset ℕ)+{w}:=by rw [a4];simp only [List.cons_append,_a0,← singleton_add];abel
    exact add_right_cancel h2
  have c:∀ v ∈ us ++ uP ++ uQ,¬ y.SameCycle a v:=fun v hv hsc=>by
    have a6:(u0 :: (us ++ uP ++ uQ)).Pairwise (fun a b=>¬ y.SameCycle a b):=by simpa [List.cons_append] using ai
    have h0:¬ y.SameCycle u0 v:=(pairwise_cons.mp a6).1 v hv;exact h0 (a9.trans hsc)
  have n:(us.map Fin.succ).map (oL y1)=bC:=by
    rw [← a2.2,map_map];refine map_congr_left (fun v hv => ?_)
    simp only [Function.comp_def,g v, c v (mem_append_left uQ (mem_append_left uP hv)),↓reduceIte]
  have o:(uP.map Fin.succ).map (oL y1)=bP:=by
    rw [← ar,map_map];refine map_congr_left (fun v hv => ?_)
    simp only [Function.comp_def,g v, c v (mem_append_left uQ (mem_append_right us hv)),↓reduceIte]
  have t:(uQ.map Fin.succ).map (oL y1)=bQ:=by rw [← as,map_map];refine map_congr_left (fun v hv => ?_);simp only [Function.comp_def,g v,c v (mem_append_right (us ++ uP) hv),↓reduceIte]
  refine ⟨x1,y1,z1,fp.succ,fq.succ,u0.succ :: us.map Fin.succ,uP.map Fin.succ,uQ.map Fin.succ,
    a3,aa,ab,a1,ac,by omega,ad,ae,af,?_,o,t,?_,?_,?_,?_⟩
  · simp only [map_cons,g u0,a9.symm,↓reduceIte,a2.1,n]
  · have i:(u0.succ :: us.map Fin.succ) ++ uP.map Fin.succ ++ uQ.map Fin.succ =
       ((u0 :: us) ++ uP ++ uQ).map Fin.succ:=by simp [map_append]
    rw [i,pairwise_map];exact ai.imp (fun {e1 e2} hne_sc hsc=>hne_sc ((f e1 e2).mp hsc))
  · intro u hu
    have a0:∃ e ∈ (u0 :: us),e.succ=u:=by
     rcases List.mem_cons.mp hu with rfl|hu'
     · exact ⟨u0,List.mem_cons_self,rfl⟩
     · rcases mem_map.mp hu' with ⟨e,he,rfl⟩;exact ⟨e,List.mem_cons_of_mem _ he,rfl⟩
    rcases a0 with ⟨e,he,rfl⟩;rcases (a8 e he).1 with ⟨c1,l,m⟩;rcases (a8 e he).2 with ⟨c2,ag,ah⟩
    exact ⟨⟨c1.succ,(f e c1).mpr l,j c1 m⟩, ⟨c2.succ,(f e c2).mpr ag,k c2 ah⟩⟩
  · intro u hu;rcases mem_map.mp hu with ⟨e,he,rfl⟩;rcases au e he with ⟨c1,l,m⟩;exact ⟨c1.succ,(f e c1).mpr l,j c1 m⟩
  · intro u hu;rcases mem_map.mp hu with ⟨e,he,rfl⟩;rcases av e he with ⟨c1,l,m⟩;exact ⟨c1.succ,(f e c1).mpr l,k c1 m⟩
private lemma _I.add_leaf_P {d p q s r w:ℕ} {bC bP bQ:List ℕ} (h:_I d p q s r bC (w :: bP) bQ):_I (d+1) (p+1) q s (r+1) bC ((w+1) :: bP) bQ:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,a7,ak,al,am,an,ao, ap,aq,ar,as,a3,au,ah,ai,aj,av⟩
 cases uP with
 | nil=>simp at a3
 | cons u0 us =>
  simp only [map_cons,List.cons.injEq] at a3;rcases aj u0 (List.mem_cons_self) with ⟨a,a8,aw⟩
  rcases _bX a7 ak al an ao ap aq ar aw with
    ⟨x1,y1,z1,a4,a9,aa,a5,ab,ac,ad,ae,f,c,i,j⟩
  have a6:oL y a=w:=by rw [← _a a8,a3.1]
  have a1:fullCycleType y1=((bC ++ ((w+1) :: bP) ++ bQ:List ℕ):Multiset ℕ):=by
    rw [a6,am] at a5
    have h2:fullCycleType y1+{w}=((bC ++ ((w+1) :: bP) ++ bQ:List ℕ):Multiset ℕ)+{w}:=by rw [a5];simp only [← coe_add,_a0,← singleton_add];abel
    exact add_right_cancel h2
  have m:(u0 :: (uC ++ us ++ uQ)).Pairwise (fun e1 e2=>¬ y.SameCycle e1 e2):=by
    have a2:(uC ++ (u0 :: us) ++ uQ).Perm (u0 :: (uC ++ us ++ uQ)):=by rw [append_assoc];have h1:(uC ++ u0 :: (us ++ uQ)).Perm (u0 :: (uC ++ (us ++ uQ))):=perm_middle;simp only [append_assoc] at h1 ⊢;exact h1
    exact (a2.pairwise_iff (fun {_ _} h h'=>h h'.symm)).mp ah
  have b:∀ v ∈ uC ++ us ++ uQ,¬ y.SameCycle a v:=fun v hv hsc =>
    (pairwise_cons.mp m).1 v hv (a8.trans hsc)
  have o:(uC.map Fin.succ).map (oL y1)=bC:=by
    rw [← as,map_map];refine map_congr_left (fun v hv => ?_)
    simp only [Function.comp_def,f v, b v (mem_append_left uQ (mem_append_left us hv)),↓reduceIte]
  have n:(us.map Fin.succ).map (oL y1)=bP:=by
    rw [← a3.2,map_map];refine map_congr_left (fun v hv => ?_)
    simp only [Function.comp_def,f v, b v (mem_append_left uQ (mem_append_right uC hv)),↓reduceIte]
  have t:(uQ.map Fin.succ).map (oL y1)=bQ:=by rw [← au,map_map];refine map_congr_left (fun v hv => ?_);simp only [Function.comp_def,f v,b v (mem_append_right (uC ++ us) hv),↓reduceIte]
  refine ⟨x1,y1,z1,fp.succ,fq.succ,uC.map Fin.succ,u0.succ :: us.map Fin.succ,uQ.map Fin.succ,
    a4,a9,aa,a1,ab,by omega,ac,ad,ae,o,?_,t,?_,?_,?_,?_⟩
  · simp only [map_cons,f u0,a8.symm,↓reduceIte,a3.1,n]
  · have g:uC.map Fin.succ ++ (u0.succ :: us.map Fin.succ) ++ uQ.map Fin.succ =
       (uC ++ (u0 :: us) ++ uQ).map Fin.succ:=by simp [map_append]
    rw [g,pairwise_map];exact ah.imp (fun {e1 e2} hne_sc hsc=>hne_sc ((c e1 e2).mp hsc))
  · intro u hu;rcases mem_map.mp hu with ⟨e,he,rfl⟩;rcases (ai e he).1 with ⟨c1,k,l⟩;rcases (ai e he).2 with ⟨c2,af,ag⟩
    exact ⟨⟨c1.succ,(c e c1).mpr k,i c1 l⟩, ⟨c2.succ,(c e c2).mpr af,j c2 ag⟩⟩
  · intro u hu
    have a0:∃ e ∈ (u0 :: us),e.succ=u:=by
     rcases List.mem_cons.mp hu with rfl|hu'
     · exact ⟨u0,List.mem_cons_self,rfl⟩
     · rcases mem_map.mp hu' with ⟨e,he,rfl⟩;exact ⟨e,List.mem_cons_of_mem _ he,rfl⟩
    rcases a0 with ⟨e,he,rfl⟩;rcases aj e he with ⟨c1,k,l⟩;exact ⟨c1.succ,(c e c1).mpr k,i c1 l⟩
  · intro u hu;rcases mem_map.mp hu with ⟨e,he,rfl⟩;rcases av e he with ⟨c1,k,l⟩;exact ⟨c1.succ,(c e c1).mpr k,j c1 l⟩
private lemma _I.inc_C_p (k:ℕ):∀ {d p q s r:ℕ} {bC bC' bP bQ:List ℕ}, List.Forall₂ (· ≤ ·) bC bC'→ bC'.sum - bC.sum=k→ _I d p q s r bC bP bQ→ _I (d+k) (p+k) q s (r+k) bC' bP bQ:=by
 induction k with
 | zero =>
  intro d p q s r bC bC' bP bQ g hk h
  have i:bC=bC':=_aR g (by omega)
  subst i;simpa using h
 | succ k ih =>
  intro d p q s r bC bC' bP bQ g hk h;have f:=_ab g
  rcases _bi g (by omega) with ⟨bMid,rest,w,a,e,b,c⟩
  have h1:=ih a (by omega) h
  have h2:=(h1.perm b (List.Perm.refl _) (List.Perm.refl _)).add_leaf_C_p;exact (h2.perm c.symm (List.Perm.refl _) (List.Perm.refl _))
private lemma _I.inc_C_q {d p q s r k:ℕ} {bC bC' bP bQ:List ℕ}
  (hle:List.Forall₂ (· ≤ ·) bC bC') (hk:bC'.sum - bC.sum=k)
  (h:_I d p q s r bC bP bQ) :
  _I (d+k) p (q+k) s (r+k) bC' bP bQ :=
 (h.swap_pq.inc_C_p k hle hk).swap_pq
private lemma _I.inc_P (k:ℕ):∀ {d p q s r:ℕ} {bC bP bP' bQ:List ℕ}, List.Forall₂ (· ≤ ·) bP bP'→ bP'.sum - bP.sum=k→ _I d p q s r bC bP bQ→ _I (d+k) (p+k) q s (r+k) bC bP' bQ:=by
 induction k with
 | zero =>
  intro d p q s r bC bP bP' bQ g hk h
  have i:bP=bP':=_aR g (by omega)
  subst i;simpa using h
 | succ k ih =>
  intro d p q s r bC bP bP' bQ g hk h;have f:=_ab g
  rcases _bi g (by omega) with ⟨bMid,rest,w,a,e,b,c⟩
  have h1:=ih a (by omega) h
  have h2:=(h1.perm (List.Perm.refl _) b (List.Perm.refl _)).add_leaf_P;exact (h2.perm (List.Perm.refl _) c.symm (List.Perm.refl _))
private lemma _I.inc_Q {d p q s r k:ℕ} {bC bP bQ bQ':List ℕ}
  (hle:List.Forall₂ (· ≤ ·) bQ bQ') (hk:bQ'.sum - bQ.sum=k)
  (h:_I d p q s r bC bP bQ) :
  _I (d+k) p (q+k) s (r+k) bC bP bQ' :=
 (h.swap_pq.inc_P k hle hk).swap_pq
private lemma _c5 (L:List ℕ) (m:∀ x ∈ L,Even x∧2≤ x):∀ (rem:ℕ),Even rem→ rem≤ L.sum - 2*L.length→∃ L':List ℕ,List.Forall₂ (· ≤ ·) L' L∧(∀ x ∈ L',Even x∧2≤ x)∧L.sum - L'.sum=rem∧L'.length=L.length:=by
 induction L with
 | nil =>
  intro rem _ e;simp at e;subst e
  exact ⟨[],List.Forall₂.nil,by simp,rfl,rfl⟩
 | cons a t ih =>
  intro rem c e;have ha:=m a (List.mem_cons_self);have f:∀ x ∈ t,Even x∧2≤ x:=fun x hx=>m x (List.mem_cons_of_mem _ hx)
  have i:2*t.length≤ t.sum:=by have:=_cd (L:=t) (a:=2) (fun x hx=>(f x hx).2);omega
  set g:=min rem (a - 2)
  have b:Even g:=by
    by_cases h:rem≤ a - 2
    · simpa [g,Nat.min_eq_left h] using c
    · rw [show g=a - 2 by omega]
      rcases ha.1 with ⟨k,rfl⟩;refine ⟨k - 1,?_⟩;omega
  have d:Even (rem - g):=by rcases c with ⟨r1,n⟩;rcases b with ⟨r2,o⟩;refine ⟨r1 - r2,?_⟩;omega
  have j:rem - g≤ t.sum - 2*t.length:=by simp only [List.sum_cons,length_cons,Nat.mul_succ] at e;omega
  rcases ih f (rem - g) d j with ⟨t',hle',hge',hsub',hlen'⟩;have l:t'.sum≤ t.sum:=_ab hle'
  refine ⟨(a - g) :: t',List.Forall₂.cons (by omega) hle',?_,?_,by simp [hlen']⟩
  · intro x hx;rcases List.mem_cons.mp hx with rfl|hx'
    · rcases ha.1 with ⟨r1,n⟩;rcases b with ⟨r2,o⟩
      exact ⟨⟨r1 - r2,by omega⟩,by omega⟩
    · exact hge' x hx'
  · simp only [List.sum_cons];omega
private lemma _cS (C:List ℕ) (b:∀ x ∈ C,2≤ x):∃ C':List ℕ,List.Forall₂ (· ≤ ·) C' C∧(∀ x ∈ C',Even x∧2≤ x)∧C.sum - C'.sum=(C.filter (fun x=>decide (Odd x))).length∧C'.length=C.length:=by
 induction C with
 | nil=>exact ⟨[],List.Forall₂.nil,by simp,rfl,rfl⟩
 | cons a t ih =>
  have ha:=b a (List.mem_cons_self);rcases ih (fun x hx=>b x (List.mem_cons_of_mem _ hx)) with ⟨t',hle',hev',hsub',hlen'⟩;have c:t'.sum≤ t.sum:=_ab hle'
  by_cases e:Odd a
  · rcases e with ⟨k,rfl⟩
    refine ⟨(2*k) :: t',List.Forall₂.cons (by omega) hle',?_,?_,by simp [hlen']⟩
    · intro x hx;rcases List.mem_cons.mp hx with rfl|hx'
      · exact ⟨⟨k,by omega⟩,by omega⟩
      · exact hev' x hx'
    · simp [show Odd (2*k+1) from ⟨k,rfl⟩];omega
  · have d:Even a:=not_odd_iff_even.mp e
    refine ⟨a :: t',List.Forall₂.cons le_rfl hle',?_,?_,by simp [hlen']⟩
    · intro x hx;rcases List.mem_cons.mp hx with rfl|hx'
      · exact ⟨d,ha⟩
      · exact hev' x hx'
    · simp [e];omega
private lemma _bO {A B:List ℕ} (h:List.Forall₂ (· ≤ ·) A B):∀ t:ℕ,t≤ B.sum - A.sum→∃ M:List ℕ,List.Forall₂ (· ≤ ·) A M∧List.Forall₂ (· ≤ ·) M B∧M.sum - A.sum=t∧A.sum≤ M.sum∧M.sum≤ B.sum:=by
 induction h with
 | nil =>
  intro t ht
  exact ⟨[],List.Forall₂.nil,List.Forall₂.nil,by simp at ht ⊢;omega,le_rfl,le_rfl⟩
 | @cons a b as bs hab htl ih =>
  intro t ht
  have c:as.sum≤ bs.sum:=by
    clear * - htl
    induction htl with
    | nil=>exact le_rfl
    | cons h1 _ ih2=>simp only [List.sum_cons];omega
  simp only [List.sum_cons] at ht;set d0:=min t (b - a)
  rcases ih (t - d0) (by simp only [d0];omega) with
    ⟨ms,h1,h2,h3,h4,h5⟩
  refine ⟨(a+d0) :: ms,List.Forall₂.cons (by omega) h1,
    List.Forall₂.cons (by simp only [d0];omega) h2,?_,?_,?_⟩
  · simp only [List.sum_cons,d0];omega
  · simp only [List.sum_cons];omega
  · simp only [List.sum_cons,d0];omega
private lemma _c4 {d p q s r kC kCp:ℕ} {C_shr C_orig bP bQ:List ℕ} (e:List.Forall₂ (· ≤ ·) C_shr C_orig) (hkC:C_orig.sum - C_shr.sum=kC) (hkCp:kCp≤ kC) (h:_I d p q s r C_shr bP bQ):_I (d+kC) (p+kCp) (q+(kC - kCp)) s (r+kC) C_orig bP bQ:=by
 rcases _bO e kCp (by omega) with ⟨c,h1,h2,h3,h4,h5⟩
 have f:=h.inc_C_p kCp h1 h3
 have g:=f.inc_C_q (k:=kC - kCp) h2 (by omega)
 have b:d+kCp+(kC - kCp)=d+kC:=by omega
 have a:r+kCp+(kC - kCp)=r+kC:=by omega
 rwa [b,a] at g
private lemma _aI {A B:List ℕ} (h:List.Forall₂ (· ≤ ·) A B):A.sum≤ B.sum:=by
 induction h with
 | nil=>exact le_rfl
 | cons h1 _ ih=>simp only [List.sum_cons];omega
private def _aN (d:ℕ) (a b c:Multiset ℕ) (w v:ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u:Fin d),
  x*y*z=1∧Transitive x y z ∧
  fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
  oL y u=w∧oL z u=v
private lemma _cR {d d':ℕ} (h:d=d') {a b c:Multiset ℕ} {w v:ℕ} (ht:_aN d a b c w v):_aN d' a b c w v:=by subst h;exact ht
private lemma _bp {d f:ℕ} {b c:Multiset ℕ} {w v:ℕ} (hr:_J d f b c w v):_aN d (f::ₘMultiset.replicate (d - f) 1) b c w v:=by rcases hr with ⟨x,y,z,u,a,e,g,h,i,j,k⟩;exact ⟨x,y,z,u,a,e,g,h,i,j,k⟩
private lemma _bG {d:ℕ} {b c:Multiset ℕ} {w v:ℕ} (ht:_V d b c w v):_aN d ((b.card+c.card - 1)::ₘMultiset.replicate (d - (b.card+c.card - 1)) 1) b c w v:=by rcases ht with ⟨x,y,z,u,a,e,f,g,h,i,j⟩;exact ⟨x,y,z,u,a,e,f,g,h,i,j⟩
private lemma _bW {d₁ d₂ w₁ w₂ v₁ v₂:ℕ} {a₁ a₂ b₁' b₂' c₁' c₂':Multiset ℕ} (a3:_aN d₁ a₁ (w₁::ₘb₁') (v₁::ₘc₁') w₁ v₁) (a4:_aN d₂ a₂ (w₂::ₘb₂') (v₂::ₘc₂') w₂ v₂):∃ x y z:Perm (Fin (d₁ + d₂)), fullCycleType x=a₁ + a₂∧fullCycleType y=(w₁ + w₂)::ₘ(b₁'+b₂')∧fullCycleType z=(v₁ + v₂)::ₘ(c₁'+c₂')∧x*y*z=1∧Transitive x y z:=by
 rcases a3 with ⟨i,e,f,j,c,o,p,q,r,s,t⟩;rcases a4 with ⟨k,g,h,l,d,u,v,w,a0,a1,a2⟩;let m:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl j:Fin d₁ ⊕ Fin d₂);let n:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr l:Fin d₁ ⊕ Fin d₂);let τ := swap m n;let x':=_i i k;let y':=_i e g * τ;let z' := τ * _i f h
 have a5:x'*y'*z'=1:=by
  calc x'*y'*z'=_i i k*_i e g*(τ * τ)*_i f h:=by simp only [x',y',z',mul_assoc]
   _=_i (i*e*f) (k*g*h):=by simp only [τ,swap_mul_self,mul_one,← _bn]
   _=1:=by rw [c,d,_bF]
 have a6:Transitive x' y' z' :=
  _cn c d o u j l
 have a7:fullCycleType x'=a₁ + a₂:=by rw [show x'=_i i k from rfl,_Q,p,v]
 have aa:¬ (_i e g).SameCycle m n:=_q e g j l;have ab:¬ (_i f h).SameCycle m n:=_q f h j l
 have a8:fullCycleType y'=(w₁ + w₂)::ₘ(b₁'+b₂'):=by
  have a:=_v (_i e g) aa;rw [_Q,_a7,_ad,q,w,s,a1] at a
  have b:fullCycleType y'+({w₁}+{w₂})=((w₁ + w₂)::ₘ(b₁'+b₂'))+({w₁}+{w₂}):=by
   calc fullCycleType y'+({w₁}+{w₂})
     = fullCycleType y'+{w₁,w₂}:=rfl
    _=(w₁::ₘb₁')+(w₂::ₘb₂')+{w₁ + w₂}:=a
    _=((w₁ + w₂)::ₘ(b₁'+b₂'))+({w₁}+{w₂}):=by simp only [← singleton_add];abel
  exact add_right_cancel b
 have a9:fullCycleType z'=(v₁ + v₂)::ₘ(c₁'+c₂'):=by
  have a:=_R (_i f h) ab;rw [_Q,_a7,_ad,r,a0,t,a2] at a
  have b:fullCycleType z'+({v₁}+{v₂})=((v₁ + v₂)::ₘ(c₁'+c₂'))+({v₁}+{v₂}):=by
   calc fullCycleType z'+({v₁}+{v₂})
     = fullCycleType z'+{v₁,v₂}:=rfl
    _=(v₁::ₘc₁')+(v₂::ₘc₂')+{v₁ + v₂}:=a
    _=((v₁ + v₂)::ₘ(c₁'+c₂'))+({v₁}+{v₂}):=by simp only [← singleton_add];abel
  exact add_right_cancel b
 exact ⟨x',y',z',a7,a8,a9,a5,a6⟩
private lemma _cV {d k₁ k₂:ℕ} (h:1≤ k₁) (i:1≤ k₂) (hd:k₁ + k₂=d):_aN d (2::ₘMultiset.replicate (d - 2) 1) {d} {k₁,k₂} d k₂:=by
 have hd2:2≤ d:=by omega
 have e:∀ x ∈ ({d}:Multiset ℕ),1≤ x:=by intro x hx;simp at hx;omega
 have f:∀ y ∈ ({k₁,k₂}:Multiset ℕ),1≤ y:=by intro y hy;simp at hy;rcases hy with rfl|rfl <;> omega
 have g:({k₁,k₂}:Multiset ℕ).sum=d:=by simp;omega
 have a:({d}+{k₁,k₂}:Multiset ℕ).gcd*(({d}:Multiset ℕ).card+({k₁,k₂}:Multiset ℕ).card - 1)≤ d:=by
  have hg:({d}+{k₁,k₂}:Multiset ℕ).gcd≤ k₁ :=
   le_of_dvd h (gcd_dvd (by simp))
  have hg2:({d}+{k₁,k₂}:Multiset ℕ).gcd≤ k₂ :=
   le_of_dvd i (gcd_dvd (by simp))
  have j:({d}:Multiset ℕ).card+({k₁,k₂}:Multiset ℕ).card - 1=2:=by simp
  rw [j];omega
 have p:_Z d {d} {k₁,k₂} :=
  _L 3 (d:=d) (b:={d}) (c:={k₁,k₂})
   (by simp) (by simp) (by simp) e f (by simp) g a
 rcases p with ⟨x,y,z,_,l,r,_,m,n,o,_,_⟩
 have k:k₂ ∈ fullCycleType z:=by rw [o];simp
 rcases _d k with ⟨u,s⟩
 have q:oL y u=d:=by have hm:oL y u ∈ fullCycleType y:=_X y u;rw [n] at hm;exact mem_singleton.mp hm
 have hc:({d}:Multiset ℕ).card+({k₁,k₂}:Multiset ℕ).card - 1=2:=by simp
 rw [hc] at m;exact ⟨x,y,z,u,l,r,m,n,o,q,s⟩
private lemma _cA {d W v:ℕ} {a' c':Multiset ℕ} (hr:_J d W (1::ₘa') (v::ₘc') 1 v):_aN (d+1) (2::ₘa') (1::ₘW::ₘMultiset.replicate (d - W) 1) ((v+1)::ₘc') 1 (v+1):=by
 rcases hr with ⟨x,y,z,u0,s,a2,a3,a4,a5,a6,a0⟩;rcases _bd s a2 u0 with ⟨o,u,w,p,q,_,_,_,c⟩;let t:=swap u0.succ (0:Fin (d+1));let x1:=t*_f x*t;let y1:=t*_f y;let z1:=_f z*t
 have k:fullCycleType x1=1::ₘW::ₘMultiset.replicate (d - W) 1:=by rw [w,a3];simp only [← singleton_add];abel
 have l:fullCycleType y1=2::ₘa':=by
  rw [a6,a4] at p
  have h2:fullCycleType y1+{1}=(2::ₘa')+{1}:=by rw [p];simp only [← singleton_add];abel
  exact add_right_cancel h2
 have m:fullCycleType z1=(v+1)::ₘc':=by
  rw [a0,a5] at q
  have h2:fullCycleType z1+{v}=((v+1)::ₘc')+{v}:=by rw [q];simp only [← singleton_add];abel
  exact add_right_cancel h2
 have n:x1 u0.succ=u0.succ:=by simp only [x1,t,mul_apply,swap_apply_left,_x,swap_apply_right]
 have e:oL x1 u0.succ=1:=(_s x1 u0.succ).mpr n
 have f:oL z1 u0.succ=v+1:=by have:=(c u0 (SameCycle.refl z u0)).1;rw [a0] at this;exact this
 have a:y1⁻¹ * x1⁻¹ * z1⁻¹ = 1:=by
  calc y1⁻¹ * x1⁻¹ * z1⁻¹ = (z1*(x1*y1))⁻¹ := by group
   _=(z1*(x1*y1*z1)*z1⁻¹)⁻¹ := by group
   _=1:=by rw [o];group
 have b:Transitive y1⁻¹ x1⁻¹ z1⁻¹ := by
  have r:Subgroup.closure ({x1,y1,z1}:Set (Perm (Fin (d+1)))) ≤
    Subgroup.closure ({y1⁻¹,x1⁻¹,z1⁻¹}:Set (Perm (Fin (d+1)))):=by
   rw [closure_le];intro g hg
   have a1:g⁻¹ ∈ ({y1⁻¹,x1⁻¹,z1⁻¹}:Set (Perm (Fin (d+1)))):=by
    simp only [mem_insert_iff,mem_singleton_iff] at hg ⊢
    rcases hg with h|h|h <;> simp [h]
   simpa using Subgroup.inv_mem _ (subset_closure a1)
  intro i j;rcases u i j with ⟨g,hg,a7⟩;exact ⟨g,r hg,a7⟩
 exact ⟨y1⁻¹,x1⁻¹,z1⁻¹,u0.succ,a,b,
  by rw [_z,l],by rw [_z,k],by rw [_z,m],
  by rw [_ce,e],by rw [_ce,f]⟩
private lemma _bu {d p q s r v₂:ℕ} {bC bP bQ:List ℕ} (e:v₂ ∈ bC) (h:_I d p q s r bC bP bQ):_aN d (Multiset.replicate ((d - r) / 2) 2+Multiset.replicate r 1) (p::ₘq::ₘMultiset.replicate s 1) ((bC ++ bP ++ bQ:List ℕ):Multiset ℕ) p v₂:=by
 rcases h with ⟨x,y,z,fp,fq,uC,uP,uQ,l,t,u,v,w,_, a0,_,_,a1,_,_,_,a2,_,_⟩
 rw [← a1] at e;rcases mem_map.mp e with ⟨u0,a3,f⟩;rcases (a2 u0 a3).1 with ⟨a,a4,a5⟩
 have b:z*x*y=1:=by
  calc z*x*y=z*(x*y*z)*z⁻¹ := by group
   _=1:=by rw [l];group
 have c:Transitive z x y:=by
  have k:Subgroup.closure ({x,y,z}:Set (Perm (Fin d))) ≤
    Subgroup.closure ({z,x,y}:Set (Perm (Fin d))):=by
   rw [closure_le];intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg
   rcases hg with rfl|rfl|rfl <;> exact subset_closure (by simp)
  intro i j;rcases t i j with ⟨g,hg,a6⟩;exact ⟨g,k hg,a6⟩
 have m:oL x (y a)=p:=by rw [_a a5,a0]
 have n:oL y (y a)=v₂:=by
  have o:y.SameCycle u0 (y a):=a4.trans ⟨1,by simp⟩
  rw [← _a o,f]
 exact ⟨z,x,y,y a,b,c,w,u,v,m,n⟩
private def _aB (d:ℕ) (a b c:Multiset ℕ) (a₁ a₂ k₁ k₂:ℕ):Prop :=
 ∃ (x y z:Perm (Fin d)) (u v:Fin d),
  x*y*z=1∧Transitive x y z ∧
  fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
  oL x u=a₁∧oL x v=a₂∧¬ x.SameCycle u v ∧
  oL z u=k₁∧oL z v=k₂∧¬ z.SameCycle u v
private lemma _ba {d d':ℕ} (h:d=d') {a b c:Multiset ℕ} {a₁ a₂ k₁ k₂:ℕ} (ht:_aB d a b c a₁ a₂ k₁ k₂):_aB d' a b c a₁ a₂ k₁ k₂:=by subst h;exact ht
private lemma _cu {d₁ d₂ a₁ a₂ b₁ b₂ k₁ k₂ l₁ l₂:ℕ} {a₁' a₂' B₁ B₂ c₁' c₂':Multiset ℕ} (bh:_aB d₁ (a₁::ₘa₂::ₘa₁') B₁ (k₁::ₘk₂::ₘc₁') a₁ a₂ k₁ k₂) (bi:_aB d₂ (b₁::ₘb₂::ₘa₂') B₂ (l₁::ₘl₂::ₘc₂') b₁ b₂ l₁ l₂):∃ x y z:Perm (Fin (d₁ + d₂)), fullCycleType x=(a₁ + b₁)::ₘ(a₂ + b₂)::ₘ(a₁'+a₂')∧fullCycleType y=B₁ + B₂∧fullCycleType z=(k₁ + l₁)::ₘ(k₂ + l₂)::ₘ(c₁'+c₂')∧x*y*z=1∧Transitive x y z:=by
 rcases bh with ⟨o,aa,a3,a6,ab,af,al,az,b0,b1, b2,b3,b4,b5,b6,b7⟩
 rcases bi with ⟨r,ac,a4,a7,ad,ag,am,b8,b9,ba, bb,bc,bd,be,bf,bg⟩
 let c:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl a6);let f:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inl ab);let d:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr a7);let k:Fin (d₁ + d₂):=finSumFinEquiv (Sum.inr ad);let τ₁:=swap c d;let τ₂:=swap f k;let x0:=_i o r;let xM := τ₁*x0;let x' := τ₂*xM;let y':=_i aa ac;let z0:=_i a3 a4;let zM:=z0 * τ₁;let z':=zM * τ₂
 have bj:x'*y'*z'=1:=by
  calc x'*y'*z' = τ₂*(τ₁*(_i o r*_i aa ac*_i a3 a4) * τ₁) * τ₂:=by simp only [x',xM,x0,y',z',zM,z0,mul_assoc]
   _ = τ₂*(τ₁*_i (o*aa*a3) (r*ac*a4) * τ₁) * τ₂:=by simp only [← _bn]
   _=1:=by rw [af,ag,_bF,mul_one];simp only [τ₁,τ₂,swap_mul_self,mul_one]
 have bq:fullCycleType y'=B₁ + B₂:=by rw [show y'=_i aa ac from rfl,_Q,b0,b9]
 have t:¬ x0.SameCycle c d:=_q o r a6 a7;have e:¬ x0.SameCycle c f:=fun h=>b4 ((_aj o r a6 ab).mp h);have l:¬ x0.SameCycle d f:=fun h=>_q o r ab a7 h.symm;have m:¬ x0.SameCycle c k:=_q o r a6 ad;have v:¬ x0.SameCycle d k:=fun h=>bd ((_aw o r a7 ad).mp h)
 have a0:¬ xM.SameCycle f k:=by rw [_F x0 e l];exact _q o r ab ad
 have an:oL xM f=a₂:=by rw [_a1 x0 e l,_a7,b3]
 have ao:oL xM k=b₂:=by rw [_a1 x0 m v,_ad,bc]
 have br:fullCycleType x'=(a₁ + b₁)::ₘ(a₂ + b₂)::ₘ(a₁'+a₂'):=by
  have bk:=_R x0 t
  rw [show x0=_i o r from rfl,_Q,_a7,_ad, az,b8,b2,bb] at bk
  have bs:fullCycleType xM=(a₁ + b₁)::ₘa₂::ₘb₂::ₘ(a₁'+a₂'):=by
   have hc:fullCycleType xM+({a₁}+{b₁}) =
       ((a₁ + b₁)::ₘa₂::ₘb₂::ₘ(a₁'+a₂'))+({a₁}+{b₁}):=by
     calc fullCycleType xM+({a₁}+{b₁})
         = fullCycleType xM+{a₁,b₁}:=rfl
       _=(a₁::ₘa₂::ₘa₁')+(b₁::ₘb₂::ₘa₂')+{a₁ + b₁}:=bk
       _=((a₁ + b₁)::ₘa₂::ₘb₂::ₘ(a₁'+a₂'))+({a₁}+{b₁}):=by simp only [← singleton_add];abel
   exact add_right_cancel hc
  have bl:=_R xM a0;rw [bs,an,ao] at bl
  have bt:fullCycleType x'+({a₂}+{b₂}) =
     ((a₁ + b₁)::ₘ(a₂ + b₂)::ₘ(a₁'+a₂'))+({a₂}+{b₂}):=by
   calc fullCycleType x'+({a₂}+{b₂})
       = fullCycleType x'+{a₂,b₂}:=rfl
     _=((a₁ + b₁)::ₘa₂::ₘb₂::ₘ(a₁'+a₂'))+{a₂ + b₂}:=bl
     _=((a₁ + b₁)::ₘ(a₂ + b₂)::ₘ(a₁'+a₂'))+({a₂}+{b₂}):=by simp only [← singleton_add];abel
  exact add_right_cancel bt
 have av:¬ z0.SameCycle c d:=_q a3 a4 a6 a7;have a1:¬ z0.SameCycle c f:=fun h=>b7 ((_aj a3 a4 a6 ab).mp h);have a2:¬ z0.SameCycle d f:=fun h=>_q a3 a4 ab a7 h.symm;have a8:¬ z0.SameCycle c k:=_q a3 a4 a6 ad;have a9:¬ z0.SameCycle d k:=fun h=>bg ((_aw a3 a4 a7 ad).mp h)
 have aw:¬ zM.SameCycle f k:=by rw [_ak z0 a1 a2];exact _q a3 a4 ab ad
 have ap:oL zM f=k₂:=by rw [_U z0 a1 a2,_a7,b6]
 have aq:oL zM k=l₂:=by rw [_U z0 a8 a9,_ad,bf]
 have bu:fullCycleType z'=(k₁ + l₁)::ₘ(k₂ + l₂)::ₘ(c₁'+c₂'):=by
  have bk:=_v z0 av
  rw [show z0=_i a3 a4 from rfl,_Q,_a7,_ad, b1,ba,b5,be] at bk
  have bv:fullCycleType zM=(k₁ + l₁)::ₘk₂::ₘl₂::ₘ(c₁'+c₂'):=by
   have hc:fullCycleType zM+({k₁}+{l₁}) =
       ((k₁ + l₁)::ₘk₂::ₘl₂::ₘ(c₁'+c₂'))+({k₁}+{l₁}):=by
     calc fullCycleType zM+({k₁}+{l₁})
         = fullCycleType zM+{k₁,l₁}:=rfl
       _=(k₁::ₘk₂::ₘc₁')+(l₁::ₘl₂::ₘc₂')+{k₁ + l₁}:=bk
       _=((k₁ + l₁)::ₘk₂::ₘl₂::ₘ(c₁'+c₂'))+({k₁}+{l₁}):=by simp only [← singleton_add];abel
   exact add_right_cancel hc
  have bl:=_v zM aw;rw [bv,ap,aq] at bl
  have bt:fullCycleType z'+({k₂}+{l₂}) =
     ((k₁ + l₁)::ₘ(k₂ + l₂)::ₘ(c₁'+c₂'))+({k₂}+{l₂}):=by
   calc fullCycleType z'+({k₂}+{l₂})
       = fullCycleType z'+{k₂,l₂}:=rfl
     _=((k₁ + l₁)::ₘk₂::ₘl₂::ₘ(c₁'+c₂'))+{k₂ + l₂}:=bl
     _=((k₁ + l₁)::ₘ(k₂ + l₂)::ₘ(c₁'+c₂'))+({k₂}+{l₂}):=by simp only [← singleton_add];abel
  exact add_right_cancel bt
 have bw:Transitive x' y' z':=by
  let G:=Subgroup.closure ({x',y',z'}:Set (Perm (Fin (d₁ + d₂))))
  have ar:x' ∈ G:=subset_closure (by simp)
  have ae:y' ∈ G:=subset_closure (by simp)
  have u:∀ a b,x'.SameCycle a b→∃ g ∈ G,g a=b:=by
   rintro a b ⟨n,rfl⟩
   exact ⟨x' ^ n,zpow_mem G ar n,rfl⟩
  have a5:∀ a b,x0.SameCycle a b→ x'.SameCycle a b:=by
   intro a b c8
   have ah:∀ p q,x0.SameCycle p q→ xM.SameCycle p q:=by
     intro p q c0
     by_cases h1:x0.SameCycle c p
     · exact ((_j x0 t p).mpr (Or.inl h1)).symm.trans
         ((_j x0 t q).mpr (Or.inl (h1.trans c0)))
     · by_cases h2:x0.SameCycle d p
       · exact ((_j x0 t p).mpr (Or.inr h2)).symm.trans
          ((_j x0 t q).mpr (Or.inr (h2.trans c0)))
       · exact (_F x0 h1 h2).mpr c0
   have hM:xM.SameCycle a b:=ah a b c8
   by_cases h1:xM.SameCycle f a
   · exact ((_j xM a0 a).mpr (Or.inl h1)).symm.trans
       ((_j xM a0 b).mpr (Or.inl (h1.trans hM)))
   · by_cases h2:xM.SameCycle k a
     · exact ((_j xM a0 a).mpr (Or.inr h2)).symm.trans
         ((_j xM a0 b).mpr (Or.inr (h2.trans hM)))
     · exact (_F xM h1 h2).mpr hM
  have as:x'.SameCycle c d:=by
   have hM:xM.SameCycle c d:=(_j x0 t d).mpr (Or.inr (SameCycle.refl _ _))
   have bx:¬ xM.SameCycle f c:=by intro h;have h1:=(_F x0 e l).mp h;exact e h1.symm
   have bz:¬ xM.SameCycle k c:=by intro h;have h1:=(_F x0 m v).mp h;exact m h1.symm
   exact (_F xM bx bz).mpr hM
  have bm:∀ a:Fin d₁,∃ g ∈ G,g c=finSumFinEquiv (Sum.inl a):=by
   have bn:∀ g₁ ∈ Subgroup.closure ({o,aa}:Set (Perm (Fin d₁))),
       ∀ a:Fin d₁,∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl (g₁ a)):=by
     intro g₁ ai
     refine closure_induction (p:=fun g₁ _=>∀ a:Fin d₁,∃ g ∈ G,g (finSumFinEquiv (Sum.inl a))=finSumFinEquiv (Sum.inl (g₁ a)))
       ?_ ?_ ?_ ?_ ai
     · intro s hs a;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with h|h
       · rw [h]
         exact u _ _ (a5 _ _ ((_aj o r a (o a)).mpr ⟨1,by simp⟩))
       · rw [h];exact ⟨y',ae,_av aa ac a⟩
     · intro a;exact ⟨1,Subgroup.one_mem G,rfl⟩
     · intro aj ay _ _ c1 c2 a;rcases c2 a with ⟨g2,c3,h2⟩;rcases c1 (ay a) with ⟨g1,c4,h1⟩
       exact ⟨g1*g2,Subgroup.mul_mem G c4 c3,by rw [mul_apply,h2,h1,mul_apply]⟩
     · intro aj _ ih a;rcases ih (aj⁻¹ a) with ⟨g,hg,h1⟩;refine ⟨g⁻¹,Subgroup.inv_mem G hg,?_⟩;rw [_E] at h1;exact (g.symm_apply_eq).mpr h1.symm
   intro a;rw [_aO af] at al;rcases al a6 a with ⟨g₁,ai,ha⟩;rcases bn g₁ ai a6 with ⟨g,hg,c9⟩
   exact ⟨g,hg,by rw [← ha];exact c9⟩
  have ax:∀ b:Fin d₂,∃ g ∈ G,g d=finSumFinEquiv (Sum.inr b):=by
   have bo:∀ g₂ ∈ Subgroup.closure ({r,ac}:Set (Perm (Fin d₂))),
       ∀ b:Fin d₂,∃ g ∈ G,g (finSumFinEquiv (Sum.inr b))=finSumFinEquiv (Sum.inr (g₂ b)):=by
     intro g₂ ak
     refine closure_induction (p:=fun g₂ _=>∀ b:Fin d₂,∃ g ∈ G,g (finSumFinEquiv (Sum.inr b))=finSumFinEquiv (Sum.inr (g₂ b)))
       ?_ ?_ ?_ ?_ ak
     · intro s hs b;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with h|h
       · rw [h]
         exact u _ _ (a5 _ _ ((_aw o r b (r b)).mpr ⟨1,by simp⟩))
       · rw [h];exact ⟨y',ae,_aq aa ac b⟩
     · intro b;exact ⟨1,Subgroup.one_mem G,rfl⟩
     · intro aj ay _ _ c1 c2 b;rcases c2 b with ⟨g2,c3,h2⟩;rcases c1 (ay b) with ⟨g1,c4,h1⟩
       exact ⟨g1*g2,Subgroup.mul_mem G c4 c3,by rw [mul_apply,h2,h1,mul_apply]⟩
     · intro aj _ ih b;rcases ih (aj⁻¹ b) with ⟨g,hg,h1⟩;refine ⟨g⁻¹,Subgroup.inv_mem G hg,?_⟩;rw [_E] at h1;exact (g.symm_apply_eq).mpr h1.symm
   intro b;rw [_aO ag] at am;rcases am a7 b with ⟨g₂,ak,hb⟩;rcases bo g₂ ak a7 with ⟨g,hg,c5⟩
   exact ⟨g,hg,by rw [← hb];exact c5⟩
  have bp:∀ w:Fin (d₁ + d₂),∃ g ∈ G,g c=w:=by
   intro w;rcases finSumFinEquiv.surjective w with ⟨s,rfl⟩;rcases s with a|b
   · exact bm a
   · rcases u c d as with ⟨gb,c5,c6⟩;rcases ax b with ⟨gr,ca,c7⟩
     exact ⟨gr*gb,Subgroup.mul_mem G ca c5,by simp [c6,c7]⟩
  intro i j;rcases bp i with ⟨gi,cb,hi⟩;rcases bp j with ⟨gj,cc,hj⟩;refine ⟨gj*gi⁻¹,Subgroup.mul_mem G cc (Subgroup.inv_mem G cb),?_⟩;have au:gi⁻¹ i=c:=(gi.symm_apply_eq).mpr hi.symm;rw [mul_apply,au,hj]
 exact ⟨x',y',z',br,bq,bu,bj,bw⟩
private lemma _aU {d p₁:ℕ} {x y z:Perm (Fin d)} (t:2≤ p₁) (n:x*y*z=1) (w:Transitive x y z) (v:fullCycleType x=p₁::ₘMultiset.replicate (d - p₁) 1) (v₀:Fin d):∃ e:Fin d,z.SameCycle v₀ e∧oL x e=p₁:=by
 by_contra hnone
 push Not at hnone
 have j:∀ e:Fin d,z.SameCycle v₀ e→ x e=e:=by
  intro e he;have hm:oL x e ∈ fullCycleType x:=_X x e;rw [v] at hm;rcases mem_cons.mp hm with a6|r
  · exact absurd a6 (hnone e he)
  · exact (_s x e).mp (Multiset.eq_of_mem_replicate r)
 have i:∀ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),
    ∀ e:Fin d,z.SameCycle v₀ e→ z.SameCycle v₀ (g e):=by
  intro g hg
  refine closure_induction (p:=fun g _=>∀ e,z.SameCycle v₀ e→ z.SameCycle v₀ (g e))
    ?_ ?_ ?_ ?_ hg
  · intro s hs e he;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with h|h|h
    · rw [h,j e he];exact he
    · rw [h]
      have a0:y e=z⁻¹ e:=by
       have h1:x (y e)=z⁻¹ e:=by have:=congrArg (fun f:Perm (Fin d)=>f e) (eq_inv_of_mul_eq_one_left n);simpa [mul_apply] using this
       have a1:z.SameCycle v₀ (z⁻¹ e):=he.trans ⟨-1,rfl⟩;have l:x (z⁻¹ e)=z⁻¹ e:=j _ a1;exact x.injective (h1.trans l.symm)
      rw [a0];exact he.trans ⟨-1,rfl⟩
    · rw [h];exact he.trans ⟨1,by simp⟩
  · intro e he;exact he
  · intro c g₂ _ _ a3 a4 e he;exact a3 _ (a4 e he)
  · intro c _ ih e he
    have o:Function.Injective (fun a:_w z v₀ =>
       (⟨c a.1,_k.mpr (ih a.1 (_k.mp a.2))⟩:_w z v₀)):=by
      intro a b a5;exact Subtype.ext (c.injective (congrArg Subtype.val a5))
    have m:=Finite.injective_iff_surjective.mp o;rcases m ⟨e,_k.mpr he⟩ with ⟨⟨a,ha⟩,a7⟩;have a2:c a=e:=congrArg Subtype.val a7;rw [show c⁻¹ e=a from (c.symm_apply_eq).mpr a2.symm];exact _k.mp ha
 have q:∀ e:Fin d,x e=e:=by intro e;rcases w v₀ e with ⟨g,hg,rfl⟩;exact j _ (i g hg v₀ (SameCycle.refl z v₀))
 have k:p₁ ∈ fullCycleType x:=by rw [v];exact mem_cons_self _ _
 rcases _d k with ⟨u,hu⟩;have h1:oL x u=1:=(_s x u).mpr (q u);omega
private lemma _cC {d p₁ w K₁ K₂:ℕ} {br cr:Multiset ℕ} (l:2≤ p₁) (hpd:p₁ + 1≤ d) (hw:2≤ w) (ad:2≤ K₂) (he:_aN (d - 1) (p₁::ₘMultiset.replicate (d - 1 - p₁) 1) ((w - 1)::ₘbr) ((K₂ - 1)::ₘK₁::ₘcr) (w - 1) (K₂ - 1)):_aB d (p₁::ₘ1::ₘMultiset.replicate (d - 1 - p₁) 1) (w::ₘbr) (K₁::ₘK₂::ₘcr) p₁ 1 K₁ K₂:=by
 rcases he with ⟨x,y,z,u,a2,af,ag,ak,ah,al,aa⟩
 rcases _t z u (by rw [aa];exact ah) with ⟨v₀,hnuv₀,hv₀⟩
 rcases _aU l a2 af ag v₀ with ⟨e,ai,am⟩;have k:¬ z.SameCycle u e:=fun h=>hnuv₀ (h.trans ai.symm)
 have m:oL z e=K₁:=by rw [← _a ai,hv₀]
 have aj:e≠ u:=fun h=>k (h ▸ SameCycle.refl z u);rcases _bd a2 af u with ⟨a3,ab,ac,a4,a5,_,_,f,j⟩;let t:=swap u.succ (0:Fin (d - 1+1));let x1:=t*_f x*t;let y1:=t*_f y;let z1:=_f z*t
 have o:d - 1+1=d:=by omega
 have p:fullCycleType x1=p₁::ₘ1::ₘMultiset.replicate (d - 1 - p₁) 1:=by rw [ac,ag];simp only [← singleton_add];abel
 have q:fullCycleType y1=w::ₘbr:=by
  rw [al,ak] at a4
  have h2:fullCycleType y1+{w - 1}=(w::ₘbr)+{w - 1}:=by rw [a4,show w - 1+1=w by omega];simp only [← singleton_add];abel
  exact add_right_cancel h2
 have r:fullCycleType z1=K₁::ₘK₂::ₘcr:=by
  rw [aa,ah] at a5
  have h2:fullCycleType z1+{K₂ - 1}=(K₁::ₘK₂::ₘcr)+{K₂ - 1}:=by rw [a5,show K₂ - 1+1=K₂ by omega];simp only [← singleton_add];abel
  exact add_right_cancel h2
 have s:oL x1 u.succ=1:=(_s x1 u.succ).mpr (by
  simp only [x1,t,mul_apply,swap_apply_left,_x,swap_apply_right])
 have v:oL x1 e.succ=p₁:=by
  have ae:t e.succ=e.succ:=swap_apply_of_ne_of_ne (fun h=>aj (Fin.succ_injective _ h)) (Fin.succ_ne_zero _);have g:t⁻¹ = t:=swap_inv _ _
  have c:∀ y,t (t y)=y:=fun y=>by rw [← mul_apply];simp [t]
  have a0:x1=t*_f x*t⁻¹ := by rw [g]
  have i:∀ a:Fin (d - 1+1),x1.SameCycle e.succ a↔(_f x).SameCycle e.succ (t a):=by
   intro a;rw [a0];constructor
   · rintro ⟨n,rfl⟩
     refine ⟨n,?_⟩;rw [conj_zpow,mul_apply,mul_apply,g,ae,c]
   · rintro ⟨n,hn⟩
     refine ⟨n,?_⟩;rw [conj_zpow,mul_apply,mul_apply,g,ae,hn,c]
  have a1:oL x1 e.succ=oL (_f x) e.succ:=by
   unfold oL
   rw [← card_image_of_injective (_w x1 e.succ) t.injective]
   congr 1;ext a
   simp only [mem_image,_k];constructor
   · rintro ⟨b,hb,rfl⟩;exact (i b).mp hb
   · intro ha;exact ⟨t a,(i (t a)).mpr (by rw [c];exact ha),c a⟩
  rw [a1,_m,am]
 have a6:¬ x1.SameCycle e.succ u.succ:=fun h=>by
  have:=_a h;omega
 have a7:oL z1 u.succ=K₂:=by have h1:oL z1 u.succ=oL z u+1:=(j u (SameCycle.refl z u)).1;rw [h1,aa];omega
 have a8:oL z1 e.succ=K₁:=by rw [(f e k).1,m]
 have a9:¬ z1.SameCycle e.succ u.succ:=fun h=>(f e k).2 h.symm
 exact _ba o ⟨x1,y1,z1,e.succ,u.succ,a3,ab,p,q,r, v,s,a6,a8,a7,a9⟩
private lemma _cB {d W₁ K₁ K₂:ℕ} {a_rem cr:Multiset ℕ} (b7:4≤ W₁) (hWd:W₁≤ d) (b8:2≤ K₁) (b9:2≤ K₂) (hm:∃ x y z:Perm (Fin (d - 2)), x*y*z=1∧Transitive x y z∧fullCycleType x=a_rem∧fullCycleType y=(W₁ - 2)::ₘMultiset.replicate (d - W₁) 1∧fullCycleType z=(K₁ - 1)::ₘ(K₂ - 1)::ₘcr):_aB d (1::ₘ1::ₘa_rem) (W₁::ₘMultiset.replicate (d - W₁) 1) (K₁::ₘK₂::ₘcr) 1 1 K₁ K₂:=by
 rcases hm with ⟨x0,y0,z0,ab,aq,b2,ar,as⟩
 have a8:K₁ - 1 ∈ fullCycleType z0:=by rw [as];simp
 rcases _d a8 with ⟨a5,ak⟩
 have p:y0⁻¹ * x0⁻¹ * z0⁻¹ = 1:=by
  calc y0⁻¹ * x0⁻¹ * z0⁻¹ = (z0*(x0*y0))⁻¹ := by group
   _=(z0*(x0*y0*z0)*z0⁻¹)⁻¹ := by group
   _=1:=by rw [ab];group
 have t:Transitive y0⁻¹ x0⁻¹ z0⁻¹ := by
  have ad:Subgroup.closure ({x0,y0,z0}:Set (Perm (Fin (d - 2)))) ≤
     Subgroup.closure ({y0⁻¹,x0⁻¹,z0⁻¹}:Set (Perm (Fin (d - 2)))):=by
   rw [closure_le];intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg;rcases hg with rfl|rfl|rfl
   · simpa using Subgroup.inv_mem _
      (subset_closure (by simp:g⁻¹ ∈ ({y0⁻¹,g⁻¹,z0⁻¹}:Set (Perm (Fin (d - 2))))))
   · simpa using Subgroup.inv_mem _
      (subset_closure (by simp:g⁻¹ ∈ ({g⁻¹,x0⁻¹,z0⁻¹}:Set (Perm (Fin (d - 2))))))
   · simpa using Subgroup.inv_mem _
      (subset_closure (by simp:g⁻¹ ∈ ({y0⁻¹,x0⁻¹,g⁻¹}:Set (Perm (Fin (d - 2))))))
  intro i j;rcases aq i j with ⟨g,hg,b3⟩;exact ⟨g,ad hg,b3⟩
 have u:fullCycleType y0⁻¹ = (W₁ - 2)::ₘMultiset.replicate (d - 2 - (W₁ - 2)) 1:=by rw [_z,ar,show d - 2 - (W₁ - 2)=d - W₁ by omega]
 rcases _aU (by omega:2≤ W₁ - 2) p t u a5 with
  ⟨a,k,l⟩
 have q:z0.SameCycle a5 a:=(_a9 z0 a5 a).mp k
 have ae:oL y0 a=W₁ - 2:=by rwa [_ce] at l
 have v:oL z0 a=K₁ - 1:=by rw [← _a q,ak]
 rcases _bd ab aq a with ⟨ac,au,b4,av,aw,_,_,_,a6⟩;let w:=swap a.succ (0:Fin (d - 2+1));let x1:=w*_f x0*w;let y1:=w*_f y0;let z1:=_f z0*w
 have al:fullCycleType x1=1::ₘa_rem:=by rw [b4,b2];simp only [← singleton_add];abel
 have a9:fullCycleType y1=(W₁ - 1)::ₘMultiset.replicate (d - W₁) 1:=by
  rw [ae,ar] at av
  have h2:fullCycleType y1+{W₁ - 2}=((W₁ - 1)::ₘMultiset.replicate (d - W₁) 1)+{W₁ - 2}:=by rw [av,show W₁ - 2+1=W₁ - 1 by omega];simp only [← singleton_add];abel
  exact add_right_cancel h2
 have aa:fullCycleType z1=K₁::ₘ(K₂ - 1)::ₘcr:=by
  rw [v,as] at aw
  have h2:fullCycleType z1+{K₁ - 1}=(K₁::ₘ(K₂ - 1)::ₘcr)+{K₁ - 1}:=by rw [aw,show K₁ - 1+1=K₁ by omega];simp only [← singleton_add];abel
  exact add_right_cancel h2
 have af:x1 a.succ=a.succ:=by simp only [x1,w,mul_apply,swap_apply_left,_x,swap_apply_right]
 have f:oL z1 a.succ=K₁:=by have h1:oL z1 a.succ=oL z0 a + 1:=(a6 a (SameCycle.refl z0 a)).1;rw [h1,v];omega
 rcases _t z1 a.succ (by rw [f];exact aa) with
  ⟨v₂0,hnu1v20,hv₂0⟩
 have r:y1⁻¹ * x1⁻¹ * z1⁻¹ = 1:=by
  calc y1⁻¹ * x1⁻¹ * z1⁻¹ = (z1*(x1*y1))⁻¹ := by group
   _=(z1*(x1*y1*z1)*z1⁻¹)⁻¹ := by group
   _=1:=by rw [ac];group
 have a0:Transitive y1⁻¹ x1⁻¹ z1⁻¹ := by
  have ad:Subgroup.closure ({x1,y1,z1}:Set (Perm (Fin (d - 2+1)))) ≤
     Subgroup.closure ({y1⁻¹,x1⁻¹,z1⁻¹}:Set (Perm (Fin (d - 2+1)))):=by
   rw [closure_le];intro g hg
   have ba:g⁻¹ ∈ ({y1⁻¹,x1⁻¹,z1⁻¹}:Set (Perm (Fin (d - 2+1)))):=by
     simp only [mem_insert_iff,mem_singleton_iff] at hg ⊢
     rcases hg with h|h|h <;> simp [h]
   simpa using Subgroup.inv_mem _ (subset_closure ba)
  intro i j;rcases au i j with ⟨g,hg,b3⟩;exact ⟨g,ad hg,b3⟩
 have a1:fullCycleType y1⁻¹ = (W₁ - 1)::ₘMultiset.replicate (d - 2+1 - (W₁ - 1)) 1:=by rw [_z,a9,show d - 2+1 - (W₁ - 1)=d - W₁ by omega]
 rcases _aU (by omega:2≤ W₁ - 1) r a0 a1 v₂0 with
  ⟨b,m,n⟩
 have c:z1.SameCycle v₂0 b:=(_a9 z1 v₂0 b).mp m
 have ag:oL y1 b=W₁ - 1:=by rwa [_ce] at n
 have a2:oL z1 b=K₂ - 1:=by rw [← _a c,hv₂0]
 have a3:¬ z1.SameCycle b a.succ:=fun h=>hnu1v20 (h.symm.trans c.symm);have o:a.succ≠ b:=fun h=>a3 (h ▸ SameCycle.refl z1 b)
 rcases _bd ac au b with ⟨ax,b5,b6,ay,az,_,_,e,a7⟩;let s:=swap b.succ (0:Fin (d - 2+1+1));let x2:=s*_f x1*s;let y2:=s*_f y1;let z2:=_f z1*s
 have am:d - 2+1+1=d:=by omega
 have an:fullCycleType x2=1::ₘ1::ₘa_rem:=by rw [b6,al];simp only [← singleton_add];abel
 have ao:fullCycleType y2=W₁::ₘMultiset.replicate (d - W₁) 1:=by
  rw [ag,a9] at ay
  have h2:fullCycleType y2+{W₁ - 1}=(W₁::ₘMultiset.replicate (d - W₁) 1)+{W₁ - 1}:=by rw [ay,show W₁ - 1+1=W₁ by omega];simp only [← singleton_add];abel
  exact add_right_cancel h2
 have ap:fullCycleType z2=K₁::ₘK₂::ₘcr:=by
  rw [a2,aa] at az
  have h2:fullCycleType z2+{K₂ - 1}=(K₁::ₘK₂::ₘcr)+{K₂ - 1}:=by rw [az,show K₂ - 1+1=K₂ by omega];simp only [← singleton_add];abel
  exact add_right_cancel h2
 have ah:x2 b.succ=b.succ:=by simp only [x2,s,mul_apply,swap_apply_left,_x,swap_apply_right]
 have a4:x2 a.succ.succ=a.succ.succ:=by have bb:a.succ.succ≠ b.succ:=fun h=>o (Fin.succ_injective _ h);have bc:s a.succ.succ=a.succ.succ:=swap_apply_of_ne_of_ne bb (Fin.succ_ne_zero _);simp only [x2,mul_apply,bc,_p,af]
 have b0:¬ x2.SameCycle a.succ.succ b.succ:=fun h=>by
  have h1:=h.eq_of_left a4;exact o (Fin.succ_injective _ h1)
 have ai:oL z2 a.succ.succ=K₁:=by rw [(e a.succ a3).1,f]
 have aj:oL z2 b.succ=K₂:=by have h1:oL z2 b.succ=oL z1 b + 1:=(a7 b (SameCycle.refl z1 b)).1;rw [h1,a2];omega
 have b1:¬ z2.SameCycle a.succ.succ b.succ:=fun h=>(e a.succ a3).2 h.symm
 exact _ba am ⟨x2,y2,z2,a.succ.succ,b.succ,ax,b5,an,ao,ap, (_s x2 _).mpr a4,(_s x2 _).mpr ah,b0,ai,aj,b1⟩
private lemma _bU {A B:List ℕ} {m:ℕ} (h:List.Forall₂ (· ≤ ·) A B) (hA:∀ x ∈ A,m≤ x):∀ y ∈ B,m≤ y:=by
 induction h with
 | nil=>intro y hy;simp at hy
 | cons hab _ ih =>
  intro y hy;rcases List.mem_cons.mp hy with rfl|hy
  · exact le_trans (hA _ (by simp)) hab
  · exact ih (fun z hz=>hA z (by simp [hz])) y hy
private lemma _bP {L:List ℕ} (h:∀ x ∈ L,Even x):Even L.sum:=by
 induction L with
 | nil=>exact ⟨0,rfl⟩
 | cons a l ih =>
  simp only [List.sum_cons]
  exact (h a (by simp)).add (ih fun x hx=>h x (by simp [hx]))
private lemma _b8 {A B:List ℕ} (h:List.Forall₂ (· ≤ ·) A B) (hA:∀ x ∈ A,Even x):(B.filter (fun x=>decide (Odd x))).length≤ B.sum - A.sum:=by
 induction h with
 | nil=>simp
 | cons hab hrest ih =>
  rename_i a b as bs
  have d:as.sum≤ bs.sum:=_aI hrest
  have ha:Even a:=hA a (by simp)
  have ih':=ih (fun x hx=>hA x (by simp [hx]))
  simp only [filter_cons,List.sum_cons]
  split_ifs with hb
  · have c:Odd b:=of_decide_eq_true hb
    have hne:a≠ b:=fun heq=>by subst heq;exact (not_odd_iff_even.mpr ha) c
    simp only [length_cons];omega
  · omega
private lemma _cG (L:List ℕ) (a1:∀ x ∈ L,2≤ x) (rC n_pq:ℕ) (a5:rC≤ L.sum - 2*L.length) (z:(L.filter (fun x=>decide (Odd x))).length≤ rC+n_pq) (a2:Even (rC+n_pq - (L.filter (fun x=>decide (Odd x))).length)):∃ L_shr:List ℕ,List.Forall₂ (· ≤ ·) L_shr L∧(∀ x ∈ L_shr,2≤ x)∧L.sum - L_shr.sum=rC∧(L_shr.filter (fun x=>decide (Odd x))).length≤ n_pq:=by
 rcases _cS L a1 with ⟨e,c,v,a0,p⟩;set g:=(L.filter (fun x=>decide (Odd x))).length;have q:e.sum≤ L.sum:=_aI c
 by_cases hrc:rC≤ g
 · rcases _bO c (g - rC) (by omega) with ⟨L_shr,f,l,a7,a3,a4⟩
   have a:∀ x ∈ L_shr,2≤ x:=_bU f (fun x hx=>(v x hx).2)
   have i:(L_shr.filter (fun x=>decide (Odd x))).length≤ g - rC:=by have:=_b8 f (fun x hx=>(v x hx).1);omega
   exact ⟨L_shr,l,a,by omega,by omega⟩
 · set r:=rC - g
   have o:r≤ e.sum - 2*e.length:=by rw [p];omega
   by_cases h:Even r
   · rcases _c5 e v r h o with ⟨L_shr,f,n,w,_⟩
     have a6:(L_shr.filter (fun x=>decide (Odd x))).length=0:=by rw [List.length_eq_zero_iff,List.filter_eq_nil_iff];intro x hx;simp only [decide_eq_true_eq,not_odd_iff_even];exact (n x hx).1
     exact ⟨L_shr,_c3 f c,fun x hx=>(n x hx).2,
      by have:=_aI f;omega,by omega⟩
   · have b:Odd r:=Nat.not_even_iff_odd.mp h
     have u:1≤ n_pq:=by rcases a2 with ⟨t,ht⟩;rcases b with ⟨m,hm⟩;omega
     have d:Even e.sum:=_bP (fun x hx=>(v x hx).1);have j:Even (r+1):=b.add_one
     have k:r+1≤ e.sum - 2*e.length:=by rcases d with ⟨s,hs⟩;rcases b with ⟨m,hm⟩;omega
     rcases _c5 e v (r+1) j k with ⟨a8,f,n,w,_⟩
     rcases _bO f 1 (by omega) with ⟨L_shr,l,y,a9,_,_⟩
     have a:∀ x ∈ L_shr,2≤ x:=_bU l (fun x hx=>(n x hx).2)
     have i:(L_shr.filter (fun x=>decide (Odd x))).length≤1:=by have:=_b8 l (fun x hx=>(n x hx).1);omega
     exact ⟨L_shr,_c3 y c,a,
      by have:=_aI f;have:=_aI l;have:=_aI y;omega,
      by omega⟩
private lemma _b5 {d p q u k r:ℕ} {M E F:Multiset ℕ} (az:E+F≤ M) (ad:∀ x ∈ M,1≤ x) (an:1≤(M - (E+F)).card) (am:∀ x ∈ M - (E+F),2≤ x) (a1:M.card+u=k) (a2:M.sum=p+q+u) (av:d=M.sum) (ao:2*k+r=M.sum) (i:(E.sum - E.card)+(F.sum - F.card)≤ r) (ap:r - ((E.sum - E.card)+(F.sum - F.card))≤(M - (E+F)).sum - 2*(M - (E+F)).card) (aa:((M - (E+F)).filter Odd).card≤ r - ((E.sum - E.card)+(F.sum - F.card))+E.card+F.card) (j:(M - (E+F)).card+E.sum+E.card≤ p) (l:(M - (E+F)).card+F.sum+F.card≤ q):∃ (C_fin P_fin Q_fin:List ℕ), (C_fin:Multiset ℕ)=M - (E+F)∧(P_fin:Multiset ℕ)=E∧(Q_fin:Multiset ℕ)=F∧_I d p q u r C_fin P_fin Q_fin:=by
 set cf:=M - (E+F);obtain ⟨C_fin,hC_fin⟩:=Quotient.exists_rep cf;obtain ⟨P_fin,hP_fin⟩:=Quotient.exists_rep E;obtain ⟨Q_fin,hQ_fin⟩:=Quotient.exists_rep F;have n:(C_fin:Multiset ℕ)=cf:=hC_fin;have a3:(P_fin:Multiset ℕ)=E:=hP_fin;have a4:(Q_fin:Multiset ℕ)=F:=hQ_fin;set rp:=E.sum - E.card;set rq:=F.sum - F.card;set rC:=r - (rp+rq);have ae:∀ x ∈ E,1≤ x:=fun x hx=>ad x (mem_of_le az (mem_add.mpr (Or.inl hx)));have af:∀ x ∈ F,1≤ x:=fun x hx=>ad x (mem_of_le az (mem_add.mpr (Or.inr hx)))
 have o:E.card≤ E.sum:=by simpa using _e ae
 have s:F.card≤ F.sum:=by simpa using _e af
 have a5:E+F+cf=M:=add_tsub_cancel_of_le az
 have b:E.card+F.card+cf.card=M.card:=by have:=congrArg Multiset.card a5;simpa [card_add] using this
 have c:E.sum+F.sum+cf.sum=M.sum:=by have:=congrArg Multiset.sum a5;simpa [sum_add] using this
 have aq:∀ x ∈ C_fin,2≤ x:=fun x hx=>am x (n ▸ mem_coe.mpr hx)
 have ag:C_fin.length=cf.card:=by rw [← n,coe_card]
 have a6:P_fin.length=E.card:=by rw [← a3,coe_card]
 have a7:Q_fin.length=F.card:=by rw [← a4,coe_card]
 have ah:C_fin.sum=cf.sum:=by rw [← n,Multiset.sum_coe]
 have ar:P_fin.sum=E.sum:=by rw [← a3,Multiset.sum_coe]
 have as:Q_fin.sum=F.sum:=by rw [← a4,Multiset.sum_coe]
 have a0:(C_fin.filter (fun x=>decide (Odd x))).length=(cf.filter Odd).card:=by rw [← n,Multiset.filter_coe,coe_card]
 have b0:Even (rC+(E.card+F.card) - (C_fin.filter (fun x=>decide (Odd x))).length):=by rw [a0,Nat.even_iff];have b1:=_bD cf;clear * - b1 a1 b c ao i aa o s;omega
 rcases _cG C_fin aq rC (E.card+F.card)
    (by clear * - ap ah ag;omega)
    (by clear * - aa a0;omega) b0 with
  ⟨C_shr,hle_C,hC_shr_ge2,hC_sub,hC_shr_odd⟩
 have a:C_shr.length=cf.card:=by rw [hle_C.length_eq,ag]
 have z:C_shr.sum≤ C_fin.sum:=_aI hle_C;let e:=List.replicate P_fin.length 1;let f:=List.replicate Q_fin.length 1
 have t:e.length=E.card:=by simp [e,a6]
 have v:f.length=F.card:=by simp [f,a7]
 have w:e.sum=E.card:=by simp [e,a6]
 have y:f.sum=F.card:=by simp [f,a7]
 have ab:(e.map (fun x=>(x - 1) / 2)).sum=0:=by simp [e]
 have ac:(f.map (fun x=>(x - 1) / 2)).sum=0:=by simp [f]
 have a8:(e.filter (fun x=>decide (Odd x))).length=E.card:=by
  have h1:decide (Odd (1:ℕ))=true:=by decide
  simp only [e,List.filter_replicate,h1,↓reduceIte,List.length_replicate,a6]
 have a9:(f.filter (fun x=>decide (Odd x))).length=F.card:=by
  have h1:decide (Odd (1:ℕ))=true:=by decide
  simp only [f,List.filter_replicate,h1,↓reduceIte,List.length_replicate,a7]
 set au:=min rC (p - (cf.card+E.sum+E.card));set b4:=rC - au;set p':=p - rp - au;set q':=q - rq - b4;have m:au≤ rC:=Nat.min_le_left _ _;have g:au≤ p - (cf.card+E.sum+E.card):=Nat.min_le_right _ _
 have h:b4≤ q - (cf.card+F.sum+F.card):=by clear * - j l a2 c ao a1 b i o s;omega
 have aw:_n (p'+q'+u) p' q' u C_shr e f:=by
  apply _cM
  · intro b2;rw [b2] at a;simp at a;clear * - a an;omega
  · exact hC_shr_ge2
  · intro x hx;rw [(List.mem_replicate.mp hx).2]
  · intro x hx;rw [(List.mem_replicate.mp hx).2]
  · intro b3;refine ⟨1,List.mem_replicate.mpr ⟨?_,rfl⟩,⟨0,rfl⟩⟩
    intro h0;exact b3 (by simp [e,h0])
  · intro b3;refine ⟨1,List.mem_replicate.mpr ⟨?_,rfl⟩,⟨0,rfl⟩⟩
    intro h0;exact b3 (by simp [f,h0])
  · rw [ab,a,t];clear * - j g o;omega
  · rw [ac,a,v];clear * - l h s;omega
  · rw [a8,a9];exact hC_shr_odd
  · rw [a,t,v];clear * - a1 b a2 ao i m g h j l o s;omega
  · rw [w,y];clear * - hC_sub z ah c a2 i m g h j l o s;omega
 have h1:=_c4 hle_C hC_sub m aw.toLeaves
 have ax:List.Forall₂ (· ≤ ·) e P_fin :=
  _b3 (fun x hx=>ae x (a3 ▸ mem_coe.mpr hx))
 have ay:List.Forall₂ (· ≤ ·) f Q_fin :=
  _b3 (fun x hx=>af x (a4 ▸ mem_coe.mpr hx))
 have h2:=h1.inc_P rp ax (by rw [ar,w])
 have h3:=h2.inc_Q ay (by rw [as,y])
 refine ⟨C_fin,P_fin,Q_fin,n,a3,a4,?_⟩
 have ai:p'+q'+u+rC+rp+rq=d:=by clear * - av a2 i m g h j l o s;omega
 have aj:p'+au+rp=p:=by clear * - g j o;omega
 have ak:q'+(rC - au)+rq=q:=by clear * - h l s;omega
 have al:0+rC+rp+rq=r:=by clear * - i;omega
 rw [ai,aj,ak,al] at h3;exact h3
private lemma _cl {d k r:ℕ} {x y z:Perm (Fin d)} (n:x*y*z=1) (q:Transitive x y z) (t:fullCycleType z=Multiset.replicate k 2+Multiset.replicate r 1) {v₁ v₂:Fin d} (u:¬ y.SameCycle v₁ v₂):∃ d₁:Fin d,y.SameCycle v₁ d₁∧oL z d₁=2:=by
 by_contra hnone;push Not at hnone
 have l:∀ e:Fin d,y.SameCycle v₁ e→ z e=e:=by
  intro e he;have hm:oL z e ∈ fullCycleType z:=_X z e;rw [t,mem_add] at hm;rcases hm with h2|h1
  · exact absurd (Multiset.eq_of_mem_replicate h2) (hnone e he)
  · exact (_s z e).mp (Multiset.eq_of_mem_replicate h1)
 have i:∀ g ∈ Subgroup.closure ({x,y,z}:Set (Perm (Fin d))),
    ∀ e:Fin d,y.SameCycle v₁ e→ y.SameCycle v₁ (g e):=by
  intro g hg
  refine closure_induction (p:=fun g _=>∀ e,y.SameCycle v₁ e→ y.SameCycle v₁ (g e))
    ?_ ?_ ?_ ?_ hg
  · intro s hs e he;simp only [mem_insert_iff,mem_singleton_iff] at hs;rcases hs with h|h|h
    · rw [h]
      have v:x e=y⁻¹ e:=by
       have h1:x*y=z⁻¹ := eq_inv_of_mul_eq_one_left n
       have h2:x e=z⁻¹ (y⁻¹ e):=by have:=congrArg (fun f:Perm (Fin d)=>f (y⁻¹ e)) h1;simpa [mul_apply] using this
       have m:z (y⁻¹ e)=y⁻¹ e:=l _ (he.trans ⟨-1,rfl⟩);have j:z⁻¹ (y⁻¹ e)=y⁻¹ e:=(z.symm_apply_eq).mpr m.symm;rw [h2,j]
      rw [v];exact he.trans ⟨-1,rfl⟩
    · rw [h];exact he.trans ⟨1,by simp⟩
    · rw [h,l e he];exact he
  · intro e he;exact he
  · intro c g₂ _ _ w a0 e he;exact w _ (a0 e he)
  · intro c _ ih e he
    have o:Function.Injective (fun a:_w y v₁ =>
       (⟨c a.1,_k.mpr (ih a.1 (_k.mp a.2))⟩:_w y v₁)):=by
      intro a b a1;exact Subtype.ext (c.injective (congrArg Subtype.val a1))
    rcases (Finite.injective_iff_surjective.mp o) ⟨e,_k.mpr he⟩ with ⟨⟨a,ha⟩,a2⟩;rw [show c⁻¹ e=a from (c.symm_apply_eq).mpr (congrArg Subtype.val a2).symm];exact _k.mp ha
 rcases q v₁ v₂ with ⟨g,hg,rfl⟩;exact u (i g hg v₁ (SameCycle.refl y v₁))
private lemma _ay {d p q s:ℕ} {x y z:Perm (Fin d)} {fp fq a:Fin d}
   (r:x*y*z=1) (a2:Transitive x y z)
   (a3:fullCycleType x=p::ₘq::ₘMultiset.replicate s 1)
   (a4:oL x fp=p) (a5:oL x fq=q) (a1:¬ x.SameCycle fp fq)
   (u:x.SameCycle (y a) fp) :
   let t:=swap a.succ (0:Fin (d+1));let ty:=swap (y a).succ (0:Fin (d+1));let x':=_f x*ty;let y':=_f y*t;let z':=_f z
   x'*y'*z'=1∧Transitive x' y' z' ∧
   fullCycleType x'=(p+1)::ₘq::ₘMultiset.replicate s 1 ∧
   fullCycleType y'+{oL y a}=fullCycleType y+{oL y a+1} ∧
   fullCycleType z'=fullCycleType z+{1} ∧
   oL x' fp.succ=p+1∧oL x' fq.succ=q∧¬ x'.SameCycle fp.succ fq.succ ∧
   oL y' 0=oL y a+1∧oL z' 0=1 ∧
   (∀ e:Fin d,¬ y.SameCycle a e→ oL y' e.succ=oL y e∧¬ y'.SameCycle 0 e.succ∧y' e.succ=(y e).succ) ∧
   (∀ e:Fin d,oL z' e.succ=oL z e∧¬ z'.SameCycle 0 e.succ) ∧
   (∀ e:Fin d,e≠ a →
    (x'.SameCycle (y' e.succ) fp.succ↔x.SameCycle (y e) fp) ∧
    (x'.SameCycle (y' e.succ) fq.succ↔x.SameCycle (y e) fq)):=by
 dsimp only
 rcases _bB r a2 a with
   ⟨hxyz',htr',hfx',hfy',hfz',a7,a8,o,b,_,f⟩
 have g:oL x (y a)=p:=by rw [_a u,a4]
 have i:fullCycleType (_f x*swap (y a).succ 0)=(p+1)::ₘq::ₘMultiset.replicate s 1:=by
   rw [g,a3] at hfx'
   have h2:fullCycleType (_f x*swap (y a).succ 0)+{p} =
     ((p+1)::ₘq::ₘMultiset.replicate s 1)+{p}:=by
    rw [hfx'];simp only [← singleton_add];abel
   exact add_right_cancel h2
 have j:(_f x*swap (y a).succ 0).SameCycle (y a).succ fp.succ :=
   (_o x (y a) (y a) fp).mpr u
 have k:oL (_f x*swap (y a).succ 0) fp.succ=p+1:=by rw [← _a j,_N (_f x) (_b x (y a)), _m,_C,g]
 have l:¬ (_f x).SameCycle (y a).succ fq.succ:=fun h =>
   a1 (u.symm.trans ((_g x (y a) fq).mp h))
 have n:¬ (_f x).SameCycle 0 fq.succ:=fun h =>
   _b x fq h.symm
 have m:oL (_f x*swap (y a).succ 0) fq.succ=q:=by rw [_U (_f x) l n,_m,a5]
 have v:¬ (_f x*swap (y a).succ 0).SameCycle fp.succ fq.succ:=fun h =>
   a1 ((_o x (y a) fp fq).mp h)
 refine ⟨hxyz',htr',i,hfy',hfz',k,m,v,a7,a8,?_,?_,?_⟩
 · intro e c;have w:e≠ a:=fun h=>c (h ▸ SameCycle.refl y a)
   have a0:swap a.succ (0:Fin (d+1)) e.succ=e.succ :=
    swap_apply_of_ne_of_ne (fun h=>w (Fin.succ_injective _ h)) (Fin.succ_ne_zero _)
   exact ⟨(b e c).1,
    fun h=>(b e c).2 (o.trans h),
    by simp [mul_apply,a0,_p]⟩
 · intro e;exact ⟨(f e).1,fun h=>_b z e h.symm⟩
 · intro e w
   have a0:swap a.succ (0:Fin (d+1)) e.succ=e.succ :=
    swap_apply_of_ne_of_ne (fun h=>w (Fin.succ_injective _ h)) (Fin.succ_ne_zero _)
   have a6:(_f y*swap a.succ (0:Fin (d+1))) e.succ=(y e).succ:=by simp [mul_apply,a0,_p]
   rw [a6]
   exact ⟨_o x (y a) (y e) fp, _o x (y a) (y e) fq⟩
private lemma _ax {α : Type*} {R : α → α → Prop} {f : α → ℕ} {l:List α} {a b:ℕ} (s:l.Pairwise R) (c:({a,b}:Multiset ℕ)≤(l.map f:Multiset ℕ)):∃ u ∈ l,∃ v ∈ l,f u=a∧f v=b∧(R u v∨R v u):=by
 induction l with
 | nil =>
  have:=Multiset.card_le_card c;simp at this
 | cons x xs ih =>
  rcases pairwise_cons.mp s with ⟨e,m⟩
  by_cases n:f x=a
  · have g:b ∈ (xs.map f:Multiset ℕ):=by
      have d:a::ₘ({b}:Multiset ℕ)≤ a::ₘ(xs.map f:Multiset ℕ):=by simpa only [insert_eq_cons,map_cons,_a0,n] using c
      have h:({b}:Multiset ℕ)≤(xs.map f:Multiset ℕ):=by rw [le_iff_count];intro k;have hc:=le_iff_count.mp d k;simp only [count_cons] at hc;omega
      exact singleton_le.mp h
    rcases mem_map.mp (mem_coe.mp g) with ⟨v,hv,p⟩
    exact ⟨x,by simp,v,by simp [hv],n,p,Or.inl (e v hv)⟩
  · by_cases o:f x=b
    · have i:a ∈ (xs.map f:Multiset ℕ):=by
       have d:b::ₘ({a}:Multiset ℕ)≤ b::ₘ(xs.map f:Multiset ℕ):=by rw [pair_comm] at c;simpa only [insert_eq_cons,map_cons,_a0,o] using c
       have h:({a}:Multiset ℕ)≤(xs.map f:Multiset ℕ):=by rw [le_iff_count];intro k;have hc:=le_iff_count.mp d k;simp only [count_cons] at hc;omega
       exact singleton_le.mp h
      rcases mem_map.mp (mem_coe.mp i) with ⟨u,hu,q⟩
      exact ⟨u,by simp [hu],x,by simp,q,o,Or.inr (e u hu)⟩
    · have j:({a,b}:Multiset ℕ)≤(xs.map f:Multiset ℕ):=by
       rw [le_iff_count];intro k;have hc:=le_iff_count.mp c k;rw [map_cons,_a0,count_cons] at hc
       split_ifs at hc with hif
       · subst hif
         have h1:({a,b}:Multiset ℕ).count (f x)=0:=by rw [count_eq_zero];simp only [insert_eq_cons,mem_cons,mem_singleton,not_or];exact ⟨n,o⟩
         omega
       · omega
      rcases ih m j with ⟨u,hu,v,hv,q,p,r⟩
      exact ⟨u,by simp [hu],v,by simp [hv],q,p,r⟩
private lemma _cw {a b:ℕ} {s0 s1 s2:Multiset ℕ} (h:s0+s1+s2={a,b}):∃ (i j:Fin 3), (i=0→ a ∈ s0)∧(i=1→ a ∈ s1)∧(i=2→ a ∈ s2)∧(j=0→ b ∈ s0)∧(j=1→ b ∈ s1)∧(j=2→ b ∈ s2)∧(i=j→(i=0→({a,b}:Multiset ℕ)≤ s0)∧(i=1→({a,b}:Multiset ℕ)≤ s1)∧(i=2→({a,b}:Multiset ℕ)≤ s2))∧s0.card=(if i=0 then 1 else 0)+(if j=0 then 1 else 0)∧s1.card=(if i=1 then 1 else 0)+(if j=1 then 1 else 0)∧s2.card=(if i=2 then 1 else 0)+(if j=2 then 1 else 0):=by
 have h1:∀ {t0 t1 t2:Multiset ℕ},t0+t1+t2={b} →
     (t0={b}∧t1=0∧t2=0)∨(t0=0∧t1={b}∧t2=0)∨(t0=0∧t1=0∧t2={b}):=by
   intro t0 t1 t2 ht;have g:=congrArg Multiset.card ht;simp only [card_add,card_singleton] at g
   have hb:b ∈ t0+t1+t2:=by rw [ht];simp
   simp only [mem_add] at hb;rcases hb with (h0|h1)|h2
   · have h0p:1≤ t0.card:=card_pos.mpr (_y h0)
     have k:t1=0:=card_eq_zero.mp (by omega)
     have l:t2=0:=card_eq_zero.mp (by omega)
     rw [k,l,add_zero,add_zero] at ht;exact Or.inl ⟨ht,k,l⟩
   · have h1p:1≤ t1.card:=card_pos.mpr (_y h1)
     have m:t0=0:=card_eq_zero.mp (by omega)
     have l:t2=0:=card_eq_zero.mp (by omega)
     rw [m,l,zero_add,add_zero] at ht;exact Or.inr (Or.inl ⟨m,ht,l⟩)
   · have h2p:1≤ t2.card:=card_pos.mpr (_y h2)
     have m:t0=0:=card_eq_zero.mp (by omega)
     have k:t1=0:=card_eq_zero.mp (by omega)
     rw [m,k,zero_add,zero_add] at ht;exact Or.inr (Or.inr ⟨m,k,ht⟩)
 have ha:a ∈ s0+s1+s2:=by rw [h];simp
 simp only [mem_add] at ha;rcases ha with (n|o)|p
 · have c:s0.erase a+s1+s2={b}:=by
     have d:=cons_erase n
     have:a::ₘ(s0.erase a+s1+s2)=a::ₘ{b}:=by
      calc a::ₘ(s0.erase a+s1+s2)=(a::ₘs0.erase a)+s1+s2:=by simp only [← singleton_add];abel
       _=s0+s1+s2:=by rw [d]
       _=a::ₘ{b}:=h
     exact _a2 this
   rcases h1 c with ⟨r0,r1,r2⟩|⟨r0,r1,r2⟩|⟨r0,r1,r2⟩
   · have d:s0={a,b}:=by rw [← cons_erase n,r0];rfl
     refine ⟨0,0,?_⟩;simp [d,r1,r2]
   · have d:s0={a}:=by rw [← cons_erase n,r0];rfl
     refine ⟨0,1,?_⟩;simp [d,r1,r2]
   · have d:s0={a}:=by rw [← cons_erase n,r0];rfl
     refine ⟨0,2,?_⟩;simp [d,r1,r2]
 · have c:s0+s1.erase a+s2={b}:=by
     have e:=cons_erase o
     have:a::ₘ(s0+s1.erase a+s2)=a::ₘ{b}:=by
      calc a::ₘ(s0+s1.erase a+s2)=s0+(a::ₘs1.erase a)+s2:=by simp only [← singleton_add];abel
       _=s0+s1+s2:=by rw [e]
       _=a::ₘ{b}:=h
     exact _a2 this
   rcases h1 c with ⟨r0,r1,r2⟩|⟨r0,r1,r2⟩|⟨r0,r1,r2⟩
   · have e:s1={a}:=by rw [← cons_erase o,r1];rfl
     refine ⟨1,0,?_⟩;simp [r0,e,r2]
   · have e:s1={a,b}:=by rw [← cons_erase o,r1];rfl
     refine ⟨1,1,?_⟩;simp [r0,e,r2]
   · have e:s1={a}:=by rw [← cons_erase o,r1];rfl
     refine ⟨1,2,?_⟩;simp [r0,e,r2]
 · have c:s0+s1+s2.erase a={b}:=by
     have f:=cons_erase p
     have:a::ₘ(s0+s1+s2.erase a)=a::ₘ{b}:=by
      calc a::ₘ(s0+s1+s2.erase a)=s0+s1+(a::ₘs2.erase a):=by simp only [← singleton_add];abel
       _=s0+s1+s2:=by rw [f]
       _=a::ₘ{b}:=h
     exact _a2 this
   rcases h1 c with ⟨r0,r1,r2⟩|⟨r0,r1,r2⟩|⟨r0,r1,r2⟩
   · have f:s2={a}:=by rw [← cons_erase p,r2];rfl
     refine ⟨2,0,?_⟩;simp [r0,r1,f]
   · have f:s2={a}:=by rw [← cons_erase p,r2];rfl
     refine ⟨2,1,?_⟩;simp [r0,r1,f]
   · have f:s2={a,b}:=by rw [← cons_erase p,r2];rfl
     refine ⟨2,2,?_⟩;simp [r0,r1,f]
private lemma _aW {S M:Multiset ℕ} (e:S≤ M) (c:∀ x ∈ S,1≤ x):((M - S)+S.map (· - 1)).card=M.card∧((M - S)+S.map (· - 1)).sum+S.card=M.sum:=by
 have b:(M - S)+S=M:=tsub_add_cancel_of_le e
 have d:(S.map (· - 1)).sum+S.card=S.sum:=by
   clear e b
   induction S using Multiset.induction with
   | empty=>simp
   | cons a s ih =>
    have ha:1≤ a:=c a (by simp)
    have ih':=ih (fun x hx=>c x (by simp [hx]))
    simp only [Multiset.map_cons,sum_cons,card_cons];omega
 constructor
 · have hc:=congrArg Multiset.card b;simp only [card_add,Multiset.card_map] at hc ⊢;exact hc
 · have hs:=congrArg Multiset.sum b;simp only [sum_add] at hs ⊢;omega
private lemma _cq {S M:Multiset ℕ} (g:S≤ M) (b:∀ x ∈ S,1≤ x):(((M - S)+S.map (· - 1)).filter Odd).card+S.card=(M.filter Odd).card+2*(S.filter Even).card:=by
 have c:(M - S)+S=M:=tsub_add_cancel_of_le g
 have j:(M.filter Odd).card=((M - S).filter Odd).card+(S.filter Odd).card:=by
  conv_lhs=>rw [← c]
  rw [Multiset.filter_add,card_add]
 have e:(S.filter Odd).card+(S.filter Even).card=S.card:=by
  clear * -
  induction S using Multiset.induction with
  | empty=>simp
  | cons a s ih =>
   by_cases ho:Odd a
   · have k:¬ Even a:=Nat.not_even_iff_odd.mpr ho
     rw [filter_cons_of_pos _ ho,Multiset.filter_cons_of_neg _ k, card_cons,card_cons]
     omega
   · have he:Even a:=not_odd_iff_even.mp ho
     rw [Multiset.filter_cons_of_neg _ ho,filter_cons_of_pos _ he, card_cons,card_cons]
     omega
 have d:((S.map (· - 1)).filter Odd).card=(S.filter Even).card:=by
  clear g c j e
  induction S using Multiset.induction with
  | empty=>simp
  | cons a s ih =>
   have ha:1≤ a:=b a (by simp)
   have i:=ih (fun x hx=>b x (by simp [hx]))
   rw [Multiset.map_cons]
   have f:Odd (a - 1)↔Even a:=by rw [Nat.odd_iff,Nat.even_iff];omega
   by_cases he:Even a
   · have ho:Odd (a - 1):=f.mpr he
     rw [filter_cons_of_pos _ ho,filter_cons_of_pos _ he, card_cons,card_cons,i]
   · have l:¬ Odd (a - 1):=fun h=>he (f.mp h);rw [Multiset.filter_cons_of_neg _ l,Multiset.filter_cons_of_neg _ he,i]
 rw [Multiset.filter_add,card_add,d];omega
private lemma _c0 {d p q u k r:ℕ} {M D E F:Multiset ℕ}
  (ax:D≤ M) (al:∀ x ∈ D,2≤ x)
  (b8:E+F≤ M) (am:∀ x ∈ M,1≤ x)
  (a0:1≤(M - (E+F)).card)
  (ay:∀ x ∈ M - (E+F),2≤ x)
  (a1:∀ x ∈ D - (E+F),3≤ x)
  (af:M.card+u=k) (an:M.sum=p+q+u) (b5:d=M.sum)
  (b6:2*k+r=M.sum)
  (f:(E.sum - E.card)+(F.sum - F.card)+(D - (E+F)).card≤ r)
  (ao:r - ((E.sum - E.card)+(F.sum - F.card))≤(M - (E+F)).sum - 2*(M - (E+F)).card)
  (az:((M - (E+F)).filter Odd).card+2*((D - (E+F)).filter Even).card≤ r - ((E.sum - E.card)+(F.sum - F.card))+E.card+F.card)
  (ap:(M - (E+F)).card+E.sum+E.card≤ p)
  (b4:(M - (E+F)).card+F.sum+F.card≤ q) :
  let D_E:=D ∩ E;let D_F:=(D - E) ∩ F;let D_C:=D - (E+F);let p_slack:=p - ((M - (E+F)).card+E.sum+E.card);let c_p:=min D_C.card p_slack;let c_q:=D_C.card - c_p;let p':=p - D_E.card - c_p;let q':=q - D_F.card - c_q;let r':=r - D.card
  let M':=(M - D)+D.map (· - 1)
  ∃ (C_fin P_fin Q_fin:List ℕ),
    (C_fin:Multiset ℕ)=((M - (E+F)) - D_C)+D_C.map (· - 1) ∧
    (P_fin:Multiset ℕ)=(E - D_E)+D_E.map (· - 1) ∧
    (Q_fin:Multiset ℕ)=(F - D_F)+D_F.map (· - 1) ∧
    M'.sum+D.card=d ∧
    p'+D_E.card+c_p=p∧q'+D_F.card+c_q=q ∧
    r'+D.card=r∧2*k+r'=M'.sum ∧
    D_E+D_F+D_C=D ∧
    c_p+c_q=D_C.card ∧
    _I M'.sum p' q' u r' C_fin P_fin Q_fin:=by
 dsimp only;set cf:=M - (E+F);have j:E+F+cf=M:=add_tsub_cancel_of_le b8;set D_E:=D ∩ E;set D_F:=(D - E) ∩ F;set D_C:=D - (E+F);have a6:D_E≤ E:=inter_le_right;have a7:D_F≤ F:=inter_le_right
 have g:D_C≤ cf:=le_iff_count.mpr (fun v=>by
  simp only [D_C,cf,count_sub]
  exact Nat.sub_le_sub_right (le_iff_count.mp ax v) _)
 have i:D_E+D_F+D_C=D:=by
  ext v
  simp only [D_E,D_F,D_C,count_add,Multiset.count_inter,count_sub];clear * -;omega
 have a:D_E.card+D_F.card+D_C.card=D.card:=by have:=congrArg Multiset.card i;simpa [card_add] using this
 have ag:∀ x ∈ D_E,2≤ x:=fun x hx=>al x (mem_of_le Multiset.inter_le_left hx)
 have ah:∀ x ∈ D_F,2≤ x:=fun x hx =>
  al x (mem_of_le (sub_le_self _ _) (mem_of_le Multiset.inter_le_left hx))
 set E':=(E - D_E)+D_E.map (· - 1)
 set F':=(F - D_F)+D_F.map (· - 1)
 set ak:=(cf - D_C)+D_C.map (· - 1)
 set M':=E'+F'+ak;have aq:∀ x ∈ E,1≤ x:=fun x hx=>am x (mem_of_le b8 (mem_add.mpr (Or.inl hx)));have ar:∀ x ∈ F,1≤ x:=fun x hx=>am x (mem_of_le b8 (mem_add.mpr (Or.inr hx)))
 have o:E.card≤ E.sum:=by simpa using _e aq
 have s:F.card≤ F.sum:=by simpa using _e ar
 have t:=_aW a6 (fun x hx=>Nat.le_trans (by decide) (ag x hx))
 have w:=_aW a7 (fun x hx=>Nat.le_trans (by decide) (ah x hx))
 have l:=_aW g (fun x hx=>Nat.le_trans (by decide) (a1 x hx))
 have a8:E'.card=E.card:=t.1;have a9:E'.sum+D_E.card=E.sum:=t.2;have ab:F'.card=F.card:=w.1;have ac:F'.sum+D_F.card=F.sum:=w.2;have h:ak.card=cf.card:=l.1;have as:ak.sum+D_C.card=cf.sum:=l.2
 have ai:∀ x ∈ E',1≤ x:=by
  intro x hx;rcases mem_add.mp hx with h1|h2
  · exact aq x (mem_of_le (sub_le_self _ _) h1)
  · rcases Multiset.mem_map.mp h2 with ⟨y,hy,rfl⟩;exact Nat.le_sub_of_add_le (ag y hy)
 have aj:∀ x ∈ F',1≤ x:=by
  intro x hx;rcases mem_add.mp hx with h1|h2
  · exact ar x (mem_of_le (sub_le_self _ _) h1)
  · rcases Multiset.mem_map.mp h2 with ⟨y,hy,rfl⟩;exact Nat.le_sub_of_add_le (ah y hy)
 have aa:∀ x ∈ ak,2≤ x:=by
  intro x hx;rcases mem_add.mp hx with h1|h2
  · exact ay x (mem_of_le (sub_le_self _ _) h1)
  · rcases Multiset.mem_map.mp h2 with ⟨y,hy,rfl⟩;exact Nat.le_sub_of_add_le (a1 y hy)
 have b0:∀ x ∈ M',1≤ x:=by
  intro x hx;simp only [M',mem_add] at hx;rcases hx with (h1|h2)|h3
  · exact ai x h1
  · exact aj x h2
  · exact Nat.le_trans (by decide) (aa x h3)
 have m:E'.card≤ E'.sum:=by simpa using _e ai
 have n:F'.card≤ F'.sum:=by simpa using _e aj
 have c:E.card+F.card+cf.card=M.card:=by have:=congrArg Multiset.card j;simpa [card_add] using this
 have e:E.sum+F.sum+cf.sum=M.sum:=by have:=congrArg Multiset.sum j;simpa [sum_add] using this
 have au:M'.card=M.card:=by simp only [M',card_add,a8,ab,h];exact c
 have a2:M'.sum+D.card=M.sum:=by simp only [M',sum_add];clear * - e a a9 ac as;omega
 have ad:M'=(M - D)+D.map (· - 1):=by
  have b9:M - D=(E - D_E)+(F - D_F)+(cf - D_C):=by
    have h1:(E - D_E)+(F - D_F)+(cf - D_C)+D=M:=by
     calc (E - D_E)+(F - D_F)+(cf - D_C)+D
       = (E - D_E)+(F - D_F)+(cf - D_C)+(D_E+D_F+D_C):=by rw [i]
      _=((E - D_E)+D_E)+((F - D_F)+D_F)+((cf - D_C)+D_C):=by ac_rfl
      _=E+F+cf:=by rw [tsub_add_cancel_of_le a6,tsub_add_cancel_of_le a7, tsub_add_cancel_of_le g]
      _=M:=j
    rw [← h1];ext v;simp only [count_sub,count_add];exact Nat.add_sub_cancel _ _
  rw [b9,← i,map_add,map_add];simp only [M',E',F',ak];ac_rfl
 set p_slack:=p - (cf.card+E.sum+E.card);set c_p:=min D_C.card p_slack;set c_q:=D_C.card - c_p;set p':=p - D_E.card - c_p;set q':=q - D_F.card - c_q;set r':=r - D.card;have a3:c_p≤ D_C.card:=Nat.min_le_left _ _;have z:c_p≤ p_slack:=Nat.min_le_right _ _
 have av:(ak.filter Odd).card+D_C.card=(cf.filter Odd).card+2*(D_C.filter Even).card :=
  _cq g (fun x hx=>Nat.le_trans (by decide) (a1 x hx))
 have b1:E'+F'≤ M':=Multiset.le_add_right (E'+F') ak
 have b:M' - (E'+F')=ak:=by ext v;simp only [M',count_sub,count_add];exact Nat.add_sub_cancel_left _ _
 have a4:ak.card+E'.sum+E'.card≤ p':=by clear * - ap a3 z a9 a8 h;omega
 have a5:ak.card+F'.sum+F'.card≤ q':=by clear * - b4 ap an e b6 af c a3 z a f o s a9 ac a8 ab h as ao;omega
 have ae:M'.sum=p'+q'+u:=by clear * - a2 an a a3 a4 a5 h a0;omega
 have b3:2*k+r'=M'.sum:=by clear * - b6 a2 f a o s a9 ac a8 ab m n;omega
 have b7:(E'.sum - E'.card)+(F'.sum - F'.card)≤ r':=by clear * - f a o s a9 ac a8 ab m n;omega
 have b2:r' - ((E'.sum - E'.card)+(F'.sum - F'.card))≤ ak.sum - 2*ak.card:=by clear * - ao f a o s a9 ac a8 ab as h m n;omega
 have aw:(ak.filter Odd).card≤ r' - ((E'.sum - E'.card)+(F'.sum - F'.card))+E'.card+F'.card:=by clear * - az av f a o s a9 ac a8 ab m n;omega
 rcases _b5 (d:=M'.sum) (p:=p') (q:=q') (u:=u) (k:=k) (r:=r')
  (M:=M') (E:=E') (F:=F')
  b1 b0 (by rw [b,h];exact a0)
  (by rw [b];exact aa)
  (by rw [au];exact af)
  ae rfl b3 b7
  (by rw [b];exact b2)
  (by rw [b];exact aw)
  (by rw [b];exact a4)
  (by rw [b];exact a5) with
  ⟨C_fin,P_fin,Q_fin,hC_fin,hP_fin,hQ_fin,hleaves⟩
 rw [b] at hC_fin;rw [← ad]
 exact ⟨C_fin,P_fin,Q_fin,hC_fin,hP_fin,hQ_fin,
  by clear * - a2 b5;omega,
  by clear * - a4 h a0;omega,
  by clear * - a5 h a0;omega,
  by clear * - b7 f a o s a9 ac a8 ab m n;omega,
  b3,i,by clear * - a3;omega,hleaves⟩
private lemma _bA {d d' p p' q q' u k r r' L₁ L₂ c_p c_q:ℕ} {M D_E D_F D_C E F cf:Multiset ℕ} {C_fin P_fin Q_fin:List ℕ} (s:2≤ L₁) (a4:2≤ L₂) (b9:({L₁,L₂}:Multiset ℕ)≤ M) (c2:d'+2=d) (bg:p'+D_E.card+c_p=p) (bh:q'+D_F.card+c_q=q) (c3:r'+2=r) (c4:2*k+r'=d') (ah:D_E+D_F+D_C={L₁,L₂}) (c5:c_p+c_q=D_C.card) (bm:(C_fin:Multiset ℕ)+(P_fin:Multiset ℕ)+(Q_fin:Multiset ℕ)=(M - {L₁,L₂})+({L₁,L₂}:Multiset ℕ).map (· - 1)) (ar:(C_fin:Multiset ℕ)=(cf - D_C)+D_C.map (· - 1)) (as:(P_fin:Multiset ℕ)=(E - D_E)+D_E.map (· - 1)) (au:(Q_fin:Multiset ℕ)=(F - D_F)+D_F.map (· - 1)) (ba:_I d' p' q' u r' C_fin P_fin Q_fin):_aB d (Multiset.replicate k 2+Multiset.replicate r 1) (p::ₘq::ₘMultiset.replicate u 1) M 1 1 L₁ L₂:=by
 rcases ba with ⟨x,y,z,fp,fq,uC,uP,uQ,c9,d5,d6,df,cu,_, d7,d8,al,d9,da,db,cv,c1,cw,cx⟩
 set M':=(M - {L₁,L₂})+({L₁,L₂}:Multiset ℕ).map (· - 1)
 have bn:(d' - r') / 2=k:=by clear * - c4;omega
 rw [bn] at cu
 have av:fullCycleType y=M':=by rw [df,← coe_add,← coe_add,bm]
 have ab:D_C+D_E+D_F={L₁,L₂}:=by rw [← ah];abel
 rcases _cw ab with
  ⟨i,j,dg,dh,di,dj,dk,dl,bw,ca,cb,dc⟩
 let f1:Bool:=if i=1 then true else if i=2 then false else decide (1≤ c_p)
 let f2:Bool:=if j=1 then true else if j=2 then false else
  decide (if i=0 then 2≤ c_p else 1≤ c_p)
 have c:(if f1 then 1 else 0)+(if f2 then 1 else 0)=D_E.card+c_p:=by
  have bi:∀ x:Fin 3,x=0∨x=1∨x=2:=by intro x;fin_cases x <;> simp
  have aw:c_p≤ D_C.card:=by clear * - c5;omega
  rw [ca] at aw;rw [cb];dsimp only [f1,f2]
  rcases bi i with rfl|rfl|rfl <;> rcases bi j with rfl|rfl|rfl <;>
    (simp at aw ⊢;try split_ifs) <;> omega
 have t:(if f1 then 0 else 1)+(if f2 then 0 else 1)=D_F.card+c_q:=by
  have bo:D_E.card+D_F.card+D_C.card=2:=by have:=congrArg Multiset.card ah;simpa [card_add] using this
  rcases Bool.eq_false_or_eq_true f1 with hf1|hf1 <;>
  rcases Bool.eq_false_or_eq_true f2 with hf2|hf2 <;>
    simp only [hf1,hf2,false_eq_true,↓reduceIte] at c ⊢ <;>
    (clear * - c c5 bo;omega)
 have a7:∀ (idx:Fin 3) (v:ℕ),
    (idx=0→ v ∈ D_C)→(idx=1→ v ∈ D_E)→(idx=2→ v ∈ D_F) →
    (idx=0→ v - 1 ∈ C_fin)∧(idx=1→ v - 1 ∈ P_fin)∧(idx=2→ v - 1 ∈ Q_fin):=by
  intro idx v h0 h1 h2
  refine ⟨fun hi=>mem_coe.mp (by rw [ar];exact mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨v,h0 hi,rfl⟩))),
    fun hi=>mem_coe.mp (by rw [as];exact mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨v,h1 hi,rfl⟩))),
    fun hi=>mem_coe.mp (by rw [au];exact mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨v,h2 hi,rfl⟩)))⟩
 have cj:∃ v₁ v₂:Fin d',
    oL y v₁=L₁ - 1∧oL y v₂=L₂ - 1∧¬ y.SameCycle v₁ v₂ ∧
    (∃ a₁,y.SameCycle v₁ a₁∧x.SameCycle (y a₁) (if f1 then fp else fq)) ∧
    (∃ a₂,y.SameCycle v₂ a₂∧x.SameCycle (y a₂) (if f2 then fp else fq)):=by
  have ac:(uC ++ uP).Pairwise (fun a b=>¬ y.SameCycle a b):=(List.pairwise_append.mp cv).1;have c6:uQ.Pairwise (fun a b=>¬ y.SameCycle a b):=(List.pairwise_append.mp cv).2.1;have e:=(List.pairwise_append.mp cv).2.2;have c7:uC.Pairwise (fun a b=>¬ y.SameCycle a b):=(List.pairwise_append.mp ac).1;have c8:uP.Pairwise (fun a b=>¬ y.SameCycle a b):=(List.pairwise_append.mp ac).2.1;have ai:=(List.pairwise_append.mp ac).2.2
  have bj:∀ (idx:Fin 3) (val:ℕ) (fb:Bool),
      (idx=0→ val ∈ C_fin)→(idx=1→ val ∈ P_fin)→(idx=2→ val ∈ Q_fin) →
      (idx=1→ fb=true)→(idx=2→ fb=false) →
      ∃ v,((idx=0∧v ∈ uC)∨(idx=1∧v ∈ uP)∨(idx=2∧v ∈ uQ)) ∧
        oL y v=val∧∃ a,y.SameCycle v a∧x.SameCycle (y a) (if fb then fp else fq):=by
    intro idx val fb h0 h1 h2 hf1 hf2
    fin_cases idx
    · have hv:val ∈ uC.map (oL y):=by rw [d9];exact h0 rfl
      rcases mem_map.mp hv with ⟨v,l,a8⟩;refine ⟨v,Or.inl ⟨rfl,l⟩,a8,?_⟩
      cases fb;exact (c1 v l).2;exact (c1 v l).1
    · have hv:val ∈ uP.map (oL y):=by rw [da];exact h1 rfl
      rcases mem_map.mp hv with ⟨v,l,a8⟩;refine ⟨v,Or.inr (Or.inl ⟨rfl,l⟩),a8,?_⟩;rw [hf1 rfl];exact cw v l
    · have hv:val ∈ uQ.map (oL y):=by rw [db];exact h2 rfl
      rcases mem_map.mp hv with ⟨v,l,a8⟩;refine ⟨v,Or.inr (Or.inr ⟨rfl,l⟩),a8,?_⟩;rw [hf2 rfl];exact cx v l
  by_cases c0:i=j
  · rcases bw c0 with ⟨h0,h1,h2⟩
    have o:∀ {S B:Multiset ℕ},({L₁,L₂}:Multiset ℕ)≤ S →
        ({L₁ - 1,L₂ - 1}:Multiset ℕ)≤ B+S.map (· - 1):=by
      intro S B dd
      have h1:(({L₁,L₂}:Multiset ℕ).map (· - 1))≤ S.map (· - 1):=Multiset.map_le_map dd
      exact le_trans (by simpa using h1) (Multiset.le_add_left _ _)
    fin_cases i
    · have bp:({L₁ - 1,L₂ - 1}:Multiset ℕ)≤(uC.map (oL y):Multiset ℕ):=by rw [d9,ar];exact o (h0 rfl)
      rcases _ax c7 bp with ⟨v₁,ad,v₂,ae,bx,bz,b0⟩;refine ⟨v₁,v₂,bx,bz,b0.elim id (fun h hc=>h hc.symm),?_,?_⟩
      · cases f1;exact (c1 v₁ ad).2;exact (c1 v₁ ad).1
      · cases f2;exact (c1 v₂ ae).2;exact (c1 v₂ ae).1
    · have ck:j=1:=c0.symm
      have bq:({L₁ - 1,L₂ - 1}:Multiset ℕ)≤(uP.map (oL y):Multiset ℕ):=by rw [da,as];exact o (h1 rfl)
      rcases _ax c8 bq with ⟨v₁,ad,v₂,ae,bx,bz,b0⟩
      have cl:f1=true:=by simp [f1]
      have cm:f2=true:=by simp [f2,ck]
      exact ⟨v₁,v₂,bx,bz,b0.elim id (fun h hc=>h hc.symm),
        by rw [cl];exact cw v₁ ad,by rw [cm];exact cw v₂ ae⟩
    · have cn:j=2:=c0.symm
      have br:({L₁ - 1,L₂ - 1}:Multiset ℕ)≤(uQ.map (oL y):Multiset ℕ):=by rw [db,au];exact o (h2 rfl)
      rcases _ax c6 br with ⟨v₁,ad,v₂,ae,bx,bz,b0⟩
      have co:f1=false:=by simp [f1]
      have cp:f2=false:=by simp [f2,cn]
      exact ⟨v₁,v₂,bx,bz,b0.elim id (fun h hc=>h hc.symm),
        by rw [co];exact cx v₁ ad,by rw [cp];exact cx v₂ ae⟩
  · have cq:=a7 i L₁ dg dh di;have cr:=a7 j L₂ dj dk dl
    rcases bj i (L₁ - 1) f1 cq.1 cq.2.1 cq.2.2 (fun h=>by simp [f1,h]) (fun h=>by simp [f1,h]) with
      ⟨v₁,bd,bx,dm⟩
    rcases bj j (L₂ - 1) f2 cr.1 cr.2.1 cr.2.2 (fun h=>by simp [f2,h]) (fun h=>by simp [f2,h]) with
      ⟨v₂,be,bz,dn⟩
    have ax:¬ y.SameCycle v₁ v₂:=by
      rcases bd with ⟨rfl,ad⟩|⟨rfl,ad⟩|⟨rfl,ad⟩ <;>
      rcases be with ⟨hj',ae⟩|⟨hj',ae⟩|⟨hj',ae⟩
      · exact absurd hj'.symm c0
      · exact ai v₁ ad v₂ ae
      · exact e v₁ (mem_append_left _ ad) v₂ ae
      · exact fun hc=>ai v₂ ae v₁ ad hc.symm
      · exact absurd hj'.symm c0
      · exact e v₁ (mem_append_right _ ad) v₂ ae
      · exact fun hc=>e v₂ (mem_append_left _ ae) v₁ ad hc.symm
      · exact fun hc=>e v₂ (mem_append_right _ ae) v₁ ad hc.symm
      · exact absurd hj'.symm c0
    exact ⟨v₁,v₂,bx,bz,ax,dm,dn⟩
 rcases cj with ⟨v₁,v₂,cy,cz,ax,⟨a₁,cc,bf⟩,⟨a₂,cd,a9⟩⟩
 have a5:oL y a₁=L₁ - 1:=by rw [← _a cc,cy]
 have ay:oL y a₂=L₂ - 1:=by rw [← _a cd,cz]
 have a0:¬ y.SameCycle a₁ a₂:=fun h=>ax ((cc.trans h).trans cd.symm);have w:a₂≠ a₁:=fun h=>a0 (h ▸ SameCycle.refl y a₁)
 have bs:∃ (x1 y1 z1:Perm (Fin (d'+1))),
    x1*y1*z1=1∧Transitive x1 y1 z1 ∧
    fullCycleType x1=(p'+if f1 then 1 else 0)::ₘ(q'+if f1 then 0 else 1)::ₘMultiset.replicate u 1 ∧
    fullCycleType y1+{L₁ - 1}=M'+{L₁} ∧
    fullCycleType z1=Multiset.replicate k 2+Multiset.replicate (r'+1) 1 ∧
    oL x1 fp.succ=p'+(if f1 then 1 else 0)∧oL x1 fq.succ=q'+(if f1 then 0 else 1) ∧
    ¬ x1.SameCycle fp.succ fq.succ ∧
    oL y1 0=L₁∧oL z1 0=1 ∧
    oL y1 a₂.succ=L₂ - 1∧¬ y1.SameCycle 0 a₂.succ ∧
    x1.SameCycle (y1 a₂.succ) (if f2 then fp.succ else fq.succ):=by
  match f1 with
  | false =>
    simp only [false_eq_true,↓reduceIte,add_zero] at bf ⊢
    have bt:fullCycleType x=q'::ₘp'::ₘMultiset.replicate u 1:=by rw [d6,cons_swap]
    rcases _ay c9 d5 bt d8 d7 (fun h=>al h.symm) bf with
      ⟨a3,am,an,af,b1,ao,ap,aq,d0,d1,a1,_,a2⟩
    refine ⟨_,_,_,a3,am,by rw [an,cons_swap],
      by rw [av,a5,show L₁ - 1+1=L₁ by clear * - s;omega] at af;exact af,
      by rw [b1,cu,replicate_succ];simp only [← singleton_add];abel,
      ap,ao,fun h=>aq h.symm,by rw [d0,a5];clear * - s;omega,d1,
      by rw [(a1 a₂ a0).1,ay],(a1 a₂ a0).2.1,?_⟩
    match f2 with
    | false =>
      simp only [false_eq_true,↓reduceIte] at a9 ⊢;exact (a2 a₂ w).1.mpr a9
    | true =>
      simp only [↓reduceIte] at a9 ⊢;exact (a2 a₂ w).2.mpr a9
  | true =>
    simp only [↓reduceIte,add_zero] at bf ⊢
    rcases _ay c9 d5 d6 d7 d8 al bf with
      ⟨a3,am,an,af,b1,ap,ao,aq,d0,d1,a1,_,a2⟩
    refine ⟨_,_,_,a3,am,an,
      by rw [av,a5,show L₁ - 1+1=L₁ by clear * - s;omega] at af;exact af,
      by rw [b1,cu,replicate_succ];simp only [← singleton_add];abel,
      ap,ao,aq,by rw [d0,a5];clear * - s;omega,d1,
      by rw [(a1 a₂ a0).1,ay],(a1 a₂ a0).2.1,?_⟩
    match f2 with
    | false =>
      simp only [false_eq_true,↓reduceIte] at a9 ⊢;exact (a2 a₂ w).2.mpr a9
    | true =>
      simp only [↓reduceIte] at a9 ⊢;exact (a2 a₂ w).1.mpr a9
 rcases bs with ⟨x1,y1,z1,a3,am,an,af,b1,ap,ao,aq, bk,bl,ag,b2,a6⟩
 have bu:∃ (x2 y2 z2:Perm (Fin (d'+1+1))),
    x2*y2*z2=1∧Transitive x2 y2 z2 ∧
    fullCycleType x2=p::ₘq::ₘMultiset.replicate u 1 ∧
    fullCycleType y2=M ∧
    fullCycleType z2=Multiset.replicate k 2+Multiset.replicate r 1 ∧
    oL z2 (0:Fin (d'+1)).succ=1∧oL z2 0=1 ∧
    ¬ z2.SameCycle (0:Fin (d'+1)).succ 0 ∧
    oL y2 (0:Fin (d'+1)).succ=L₁∧oL y2 0=L₂ ∧
    ¬ y2.SameCycle (0:Fin (d'+1)).succ 0:=by
  have aj:∀ {y2:Perm (Fin (d'+1+1))},
      fullCycleType y2+{oL y1 a₂.succ}=fullCycleType y1+{oL y1 a₂.succ+1} →
      fullCycleType y2=M:=by
    intro y2 d4
    rw [ag,show L₂ - 1+1=L₂ by clear * - a4;omega] at d4
    have cs:M'+{L₁,L₂}=M+{L₁ - 1,L₂ - 1}:=by
      have bv:=tsub_add_cancel_of_le b9
      have ct:({L₁,L₂}:Multiset ℕ).map (· - 1)={L₁ - 1,L₂ - 1}:=by simp
      calc ((M - {L₁,L₂})+({L₁,L₂}:Multiset ℕ).map (· - 1))+{L₁,L₂}
         = ((M - {L₁,L₂})+{L₁,L₂})+({L₁ - 1,L₂ - 1}:Multiset ℕ):=by rw [ct];ac_rfl
        _=M+{L₁ - 1,L₂ - 1}:=by rw [bv]
    have hc:fullCycleType y2+({L₁ - 1}+{L₂ - 1})=M+({L₁ - 1}+{L₂ - 1}):=by
      calc fullCycleType y2+({L₁ - 1}+{L₂ - 1})
         = (fullCycleType y2+{L₂ - 1})+{L₁ - 1}:=by ac_rfl
        _=(fullCycleType y1+{L₂})+{L₁ - 1}:=by rw [d4]
        _=(fullCycleType y1+{L₁ - 1})+{L₂}:=by ac_rfl
        _=(M'+{L₁})+{L₂}:=by rw [af]
        _=M'+{L₁,L₂}:=by simp only [insert_eq_cons,← singleton_add];ac_rfl
        _=M+{L₁ - 1,L₂ - 1}:=cs
        _=M+({L₁ - 1}+{L₂ - 1}):=rfl
    exact add_right_cancel hc
  have ak:∀ {z2:Perm (Fin (d'+1+1))},
      fullCycleType z2=fullCycleType z1+{1} →
      fullCycleType z2=Multiset.replicate k 2+Multiset.replicate r 1:=by
    intro z2 de
    rw [de,b1,show r=r'+1+1 by clear * - c3;omega,replicate_succ]
    simp only [← singleton_add];abel
  have f:¬ y1.SameCycle a₂.succ 0:=fun h=>b2 h.symm
  match f2 with
  | false =>
    simp only [false_eq_true,↓reduceIte] at a6 c t
    have bb:fullCycleType x1=(q'+if f1 then 0 else 1)::ₘ(p'+if f1 then 1 else 0)::ₘMultiset.replicate u 1:=by rw [an,cons_swap]
    rcases _ay a3 am bb ao ap (fun h=>aq h.symm) a6 with
      ⟨aa,b3,b4,b5,b6,_,_,_,b7,b8,m,n,_⟩
    refine ⟨_,_,_,aa,b3,?_,aj b5,ak b6,
      by rw [(n 0).1,bl],b8,fun h=>(n 0).2 h.symm,
      by rw [(m 0 f).1,bk],by rw [b7,ag];clear * - a4;omega,
      fun h=>(m 0 f).2.1 h.symm⟩
    rw [b4,cons_swap,show p'+(if f1 then 1 else 0)=p by clear * - bg c;omega,
      show q'+(if f1 then 0 else 1)+1=q by clear * - bh t;omega]
  | true =>
    simp only [↓reduceIte] at a6 c t
    rcases _ay a3 am an ap ao aq a6 with
      ⟨aa,b3,b4,b5,b6,_,_,_,b7,b8,m,n,_⟩
    refine ⟨_,_,_,aa,b3,?_,aj b5,ak b6,
      by rw [(n 0).1,bl],b8,fun h=>(n 0).2 h.symm,
      by rw [(m 0 f).1,bk],by rw [b7,ag];clear * - a4;omega,
      fun h=>(m 0 f).2.1 h.symm⟩
    rw [b4,show p'+(if f1 then 1 else 0)+1=p by clear * - bg c;omega,
      show q'+(if f1 then 0 else 1)=q by clear * - bh t;omega]
 rcases bu with ⟨x2,y2,z2,aa,b3,b4,b5,b6,ce,cg,d2,ch,ci,d3⟩
 have az:z2*x2*y2=1:=by
  calc z2*x2*y2=z2*(x2*y2*z2)*z2⁻¹ := by group
    _=1:=by rw [aa];group
 have bc:Transitive z2 x2 y2:=by
  have bv:Subgroup.closure ({x2,y2,z2}:Set (Perm (Fin (d'+1+1)))) ≤
      Subgroup.closure ({z2,x2,y2}:Set (Perm (Fin (d'+1+1)))):=by
    rw [closure_le];intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl <;> exact subset_closure (by simp)
  intro a b;rcases b3 a b with ⟨g,hg,dp⟩;exact ⟨g,bv hg,dp⟩
 exact _ba (by clear * - c2;omega)
  ⟨z2,x2,y2,(0:Fin (d'+1)).succ,0,az,bc,b6,b4,b5, ce,cg,d2,ch,ci,d3⟩
private lemma _bI {d d' p p' q q' u k r r' L₁ L₂ c_p c_q:ℕ} {M D_E D_F D_C E F cf:Multiset ℕ} {C_fin P_fin Q_fin:List ℕ} (m:2≤ L₂) (a0:({L₁,L₂}:Multiset ℕ)≤ M) (b8:d'+1=d) (a1:p'+D_E.card+c_p=p) (a2:q'+D_F.card+c_q=q) (b9:r'+1=r) (ba:2*k+r'=d') (a3:D_E+D_F+D_C={L₂}) (s:c_p+c_q=D_C.card) (a8:(C_fin:Multiset ℕ)+(P_fin:Multiset ℕ)+(Q_fin:Multiset ℕ)=(M - {L₂})+({L₂}:Multiset ℕ).map (· - 1)) (ay:(C_fin:Multiset ℕ)=(cf - D_C)+D_C.map (· - 1)) (az:(P_fin:Multiset ℕ)=(E - D_E)+D_E.map (· - 1)) (b0:(Q_fin:Multiset ℕ)=(F - D_F)+D_F.map (· - 1)) (am:_I d' p' q' u r' C_fin P_fin Q_fin):_aB d (Multiset.replicate k 2+Multiset.replicate r 1) (p::ₘq::ₘMultiset.replicate u 1) M 2 1 L₁ L₂:=by
 rcases am with ⟨x,y,z,fp,fq,uC,uP,uQ,b7,bs,c2,cd,bt,_, c3,c4,a6,c5,c6,c7,ce,c8,cg,ch⟩
 set M':=(M - {L₂})+({L₂}:Multiset ℕ).map (· - 1)
 have b1:(d' - r') / 2=k:=by clear * - ba;omega
 rw [b1] at bt
 have b2:fullCycleType y=M':=by rw [cd,← coe_add,← coe_add,a8]
 have a9:((uC ++ uP ++ uQ).map (oL y):Multiset ℕ)=M':=by rw [map_append,map_append,c5,c6,c7,← coe_add,← coe_add,a8]
 have c:D_E.card+D_F.card+D_C.card=1:=by have:=congrArg Multiset.card a3;simpa [card_add] using this
 have aa:({L₁,L₂ - 1}:Multiset ℕ)≤ M':=by
  have b3:L₁ ∈ M - {L₂}:=by
    have hc:=le_iff_count.mp a0 L₁;rw [← count_pos,count_sub]
    by_cases bf:L₁=L₂
    · subst bf;simp only [insert_eq_cons,count_cons_self,Multiset.count_singleton_self] at hc ⊢;omega
    · have h0:({L₂}:Multiset ℕ).count L₁=0:=count_eq_zero.mpr (by simp [bf])
      rw [insert_eq_cons,count_cons_self] at hc;rw [h0];omega
  have h1:({L₁}:Multiset ℕ)≤ M - {L₂}:=singleton_le.mpr b3
  have h2:({L₂ - 1}:Multiset ℕ)≤({L₂}:Multiset ℕ).map (· - 1):=by simp
  exact le_trans (by rfl) (add_le_add h1 h2)
 have bn:∃ v₁ v₂:Fin d',∃ (fb:Bool),
    (p'+(if fb then 1 else 0)=p∧q'+(if fb then 0 else 1)=q) ∧
    oL y v₁=L₁∧oL y v₂=L₂ - 1∧¬ y.SameCycle v₁ v₂ ∧
    ∃ a₂,y.SameCycle v₂ a₂∧x.SameCycle (y a₂) (if fb then fp else fq):=by
  have e:∀ (v₂:Fin d'),v₂ ∈ uC ++ uP ++ uQ→ oL y v₂=L₂ - 1 →
      ∃ v₁ ∈ uC ++ uP ++ uQ,oL y v₁=L₁∧¬ y.SameCycle v₁ v₂:=by
    intro v₂ b6 ag;rcases _co b6 with ⟨ar,ah⟩
    have a7:((ar.map (oL y):List ℕ):Multiset ℕ)=M'.erase (L₂ - 1):=by
      have h1:((v₂ :: ar).map (oL y):Multiset ℕ)=M':=by rw [← a9];exact coe_eq_coe.mpr (ah.symm.map (oL y))
      simp only [map_cons,_a0,ag] at h1;rw [← h1,Multiset.erase_cons_head]
    have an:L₁ ∈ ((ar.map (oL y):List ℕ):Multiset ℕ):=by
      rw [a7];have hc:=le_iff_count.mp aa L₁;rw [← count_pos]
      by_cases bf:L₁=L₂ - 1
      · subst bf;rw [Multiset.count_erase_self];simp only [insert_eq_cons,count_cons_self,Multiset.count_singleton_self] at hc;omega
      · rw [count_erase_of_ne bf];rw [insert_eq_cons,count_cons_self] at hc;omega
    rcases mem_map.mp (mem_coe.mp an) with ⟨v₁,t,aw⟩
    have ab:(v₂ :: ar).Pairwise (fun a b=>¬ y.SameCycle a b) :=
      (ah.pairwise_iff (fun {_ _} h hc=>h hc.symm)).mp ce
    have av:¬ y.SameCycle v₂ v₁:=(pairwise_cons.mp ab).1 v₁ t
    exact ⟨v₁,ah.mem_iff.mpr (by simp [t]),aw,fun hc=>av hc.symm⟩
  have ac:L₂ ∈ D_E+D_F+D_C:=by rw [a3];simp
  simp only [mem_add] at ac;rcases ac with (c9|ca)|cb
  · have bb:D_E.card=1:=by have ad:=card_pos.mpr (_y c9);clear * - ad c;omega
    have bo:L₂ - 1 ∈ uP.map (oL y):=by
      rw [c6];exact mem_coe.mp (by
        rw [az];exact mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨L₂,c9,rfl⟩)))
    rcases mem_map.mp bo with ⟨v₂,as,ag⟩;rcases e v₂ (mem_append_left _ (mem_append_right _ as)) ag with ⟨v₁,_,aw,av⟩
    exact ⟨v₁,v₂,true,⟨by simp only [↓reduceIte];clear * - a1 bb c s;omega,
      by simp only [↓reduceIte];clear * - a2 bb c s;omega⟩,aw,ag,av,cg v₂ as⟩
  · have bc:D_F.card=1:=by have ad:=card_pos.mpr (_y ca);clear * - ad c;omega
    have bp:L₂ - 1 ∈ uQ.map (oL y):=by
      rw [c7];exact mem_coe.mp (by
        rw [b0];exact mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨L₂,ca,rfl⟩)))
    rcases mem_map.mp bp with ⟨v₂,as,ag⟩;rcases e v₂ (mem_append_right _ as) ag with ⟨v₁,_,aw,av⟩
    exact ⟨v₁,v₂,false,⟨by simp only [false_eq_true,↓reduceIte];clear * - a1 bc c s;omega,
      by simp only [false_eq_true,↓reduceIte];clear * - a2 bc c s;omega⟩,aw,ag,av,ch v₂ as⟩
  · have ao:D_C.card=1:=by have ad:=card_pos.mpr (_y cb);clear * - ad c;omega
    have bq:L₂ - 1 ∈ uC.map (oL y):=by
      rw [c5];exact mem_coe.mp (by
        rw [ay];exact mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨L₂,cb,rfl⟩)))
    rcases mem_map.mp bq with ⟨v₂,as,ag⟩;rcases e v₂ (mem_append_left _ (mem_append_left _ as)) ag with ⟨v₁,_,aw,av⟩
    by_cases aq:c_p=1
    · exact ⟨v₁,v₂,true,⟨by simp only [↓reduceIte];clear * - a1 ao c s aq;omega,
        by simp only [↓reduceIte];clear * - a2 ao c s aq;omega⟩,aw,ag,av,(c8 v₂ as).1⟩
    · exact ⟨v₁,v₂,false,⟨by simp only [false_eq_true,↓reduceIte];clear * - a1 ao c s aq;omega,
        by simp only [false_eq_true,↓reduceIte];clear * - a2 ao c s aq;omega⟩,aw,ag,av,(c8 v₂ as).2⟩
 rcases bn with ⟨v₁,v₂,fb,⟨n,o⟩,bu,bv,ax,a₂,bg,au⟩;rcases _cl b7 bs bt ax with ⟨f,bh,bi⟩
 have w:oL y a₂=L₂ - 1:=by rw [← _a bg,bv]
 have ae:oL y f=L₁:=by rw [← _a bh,bu]
 have i:¬ y.SameCycle a₂ f:=fun h=>ax ((bh.trans h.symm).trans bg.symm)
 have bd:M'+{L₂}=M+{L₂ - 1}:=by
  have b4:({L₂}:Multiset ℕ)≤ M:=le_trans (by rw [singleton_le];simp) a0
  calc ((M - {L₂})+({L₂}:Multiset ℕ).map (· - 1))+{L₂}
      = ((M - {L₂})+{L₂})+{L₂ - 1}:=by simp;abel
    _=M+{L₂ - 1}:=by rw [tsub_add_cancel_of_le b4]
 have be:∃ (x1 y1 z1:Perm (Fin (d'+1))),
    x1*y1*z1=1∧Transitive x1 y1 z1 ∧
    fullCycleType x1=p::ₘq::ₘMultiset.replicate u 1 ∧
    fullCycleType y1=M ∧
    fullCycleType z1=Multiset.replicate k 2+Multiset.replicate r 1 ∧
    oL z1 f.succ=2∧oL z1 0=1∧¬ z1.SameCycle f.succ 0 ∧
    oL y1 f.succ=L₁∧oL y1 0=L₂∧¬ y1.SameCycle f.succ 0:=by
  have a4:∀ {y1:Perm (Fin (d'+1))},
      fullCycleType y1+{oL y a₂}=fullCycleType y+{oL y a₂ + 1} →
      fullCycleType y1=M:=by
    intro y1 c1
    rw [w,b2,show L₂ - 1+1=L₂ by clear * - m;omega] at c1
    exact add_right_cancel (c1.trans bd)
  have a5:∀ {z1:Perm (Fin (d'+1))},
      fullCycleType z1=fullCycleType z+{1} →
      fullCycleType z1=Multiset.replicate k 2+Multiset.replicate r 1:=by
    intro z1 cc
    rw [cc,bt,show r=r'+1 by clear * - b9;omega,replicate_succ]
    simp only [← singleton_add];abel
  cases fb
  · simp only [false_eq_true,↓reduceIte,add_zero] at n o au
    have b5:fullCycleType x=q'::ₘp'::ₘMultiset.replicate u 1:=by rw [c2,cons_swap]
    rcases _ay b7 bs b5 c4 c3 (fun h=>a6 h.symm) au with
      ⟨v,ai,aj,ak,al,_,_,_,bw,bx,j,l,_⟩
    refine ⟨_,_,_,v,ai,by rw [aj,cons_swap,n,o],
      a4 ak,a5 al,
      by rw [(l f).1,bi],bx,fun h=>(l f).2 h.symm,
      by rw [(j f i).1,ae],by rw [bw,w];clear * - m;omega,
      fun h=>(j f i).2.1 h.symm⟩
  · simp only [↓reduceIte,add_zero] at n o au
    rcases _ay b7 bs c2 c3 c4 a6 au with
      ⟨v,ai,aj,ak,al,_,_,_,bw,bx,j,l,_⟩
    refine ⟨_,_,_,v,ai,by rw [aj,n,o],
      a4 ak,a5 al,
      by rw [(l f).1,bi],bx,fun h=>(l f).2 h.symm,
      by rw [(j f i).1,ae],by rw [bw,w];clear * - m;omega,
      fun h=>(j f i).2.1 h.symm⟩
 rcases be with ⟨x1,y1,z1,v,ai,aj,ak,al,bj,bk,bz,bl,bm,c0⟩
 have af:z1*x1*y1=1:=by
  calc z1*x1*y1=z1*(x1*y1*z1)*z1⁻¹ := by group
    _=1:=by rw [v];group
 have ap:Transitive z1 x1 y1:=by
  have br:Subgroup.closure ({x1,y1,z1}:Set (Perm (Fin (d'+1)))) ≤
      Subgroup.closure ({z1,x1,y1}:Set (Perm (Fin (d'+1)))):=by
    rw [closure_le];intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg
    rcases hg with rfl|rfl|rfl <;> exact subset_closure (by simp)
  intro a b;rcases ai a b with ⟨g,hg,ci⟩;exact ⟨g,br hg,ci⟩
 exact _ba (by clear * - b8;omega)
  ⟨z1,x1,y1,f.succ,0,af,ap,al,aj,ak, bj,bk,bz,bl,bm,c0⟩
private lemma _aT {d p q u k r L₁ L₂:ℕ} {M D E F:Multiset ℕ} (m3:Bool) (b:D=if m3 then {L₂} else {L₁,L₂}) (c:(if m3 then 1 else 2)≤ L₁) (f:2≤ L₂) (e:({L₁,L₂}:Multiset ℕ)≤ M) (a8:E+F≤ M) (m:∀ x ∈ M,1≤ x) (n:1≤(M - (E+F)).card) (h:∀ x ∈ M - (E+F),2≤ x) (i:∀ x ∈ D - (E+F),3≤ x) (j:M.card+u=k) (o:M.sum=p+q+u) (a3:d=M.sum) (a6:2*k+r=M.sum) (s:(E.sum - E.card)+(F.sum - F.card)+(D - (E+F)).card≤ r) (t:r - ((E.sum - E.card)+(F.sum - F.card))≤(M - (E+F)).sum - 2*(M - (E+F)).card) (l:((M - (E+F)).filter Odd).card+2*((D - (E+F)).filter Even).card≤ r - ((E.sum - E.card)+(F.sum - F.card))+E.card+F.card) (w:(M - (E+F)).card+E.sum+E.card≤ p) (y:(M - (E+F)).card+F.sum+F.card≤ q):_aB d (Multiset.replicate k 2+Multiset.replicate r 1) (p::ₘq::ₘMultiset.replicate u 1) M (if m3 then 2 else 1) 1 L₁ L₂:=by
 have g:D≤ M:=by
   rw [b];cases m3
   · simp only [false_eq_true,↓reduceIte];exact e
   · simp only [↓reduceIte];exact le_trans (singleton_le.mpr (by simp)) e
 have z:∀ x ∈ D,2≤ x:=by
   intro x hx;rw [b] at hx;cases m3 <;> simp at hx c ⊢
   · rcases hx with rfl|rfl <;> omega
   · subst hx;omega
 rcases _c0 g z a8 m n h i
   j o a3 a6 s t l w y with
   ⟨C_fin,P_fin,Q_fin,hC_fin,hP_fin,hQ_fin,hd'_eq,hp'_eq,hq'_eq,hr'_eq,h2kr', hD_part,hcpq,hleaves⟩
 have a:(C_fin:Multiset ℕ)+(P_fin:Multiset ℕ)+(Q_fin:Multiset ℕ) =
     (M - D)+D.map (· - 1):=by
   rw [hC_fin,hP_fin,hQ_fin];have a0:D ∩ E≤ E:=inter_le_right;have a1:(D - E) ∩ F≤ F:=inter_le_right
   have a2:D - (E+F)≤ M - (E+F):=le_iff_count.mpr (fun v=>by
     simp only [count_sub]
     exact Nat.sub_le_sub_right (le_iff_count.mp g v) _)
   have a7:M - D=(E - (D ∩ E))+(F - ((D - E) ∩ F))+((M - (E+F)) - (D - (E+F))):=by
     have h1:(E - (D ∩ E))+(F - ((D - E) ∩ F))+((M - (E+F)) - (D - (E+F)))+D=M:=by
      calc _=(E - (D ∩ E))+(F - ((D - E) ∩ F))+((M - (E+F)) - (D - (E+F))) +
         ((D ∩ E)+((D - E) ∩ F)+(D - (E+F))):=by rw [hD_part]
       _=((E - (D ∩ E))+(D ∩ E))+((F - ((D - E) ∩ F))+((D - E) ∩ F)) +
        (((M - (E+F)) - (D - (E+F)))+(D - (E+F))):=by ac_rfl
       _=E+F+(M - (E+F)):=by rw [tsub_add_cancel_of_le a0,tsub_add_cancel_of_le a1, tsub_add_cancel_of_le a2]
       _=M:=add_tsub_cancel_of_le a8
     conv_lhs=>rw [← h1]
     ext v;simp only [count_sub,count_add];exact Nat.add_sub_cancel _ _
   rw [a7]
   conv_rhs=>arg 2;rw [← hD_part]
   rw [map_add,map_add];ac_rfl
 cases m3
 · simp only [false_eq_true,↓reduceIte] at b c ⊢
   have a4:D.card=2:=by rw [b];simp
   rw [a4] at hd'_eq hr'_eq h2kr' hleaves;rw [b] at a
   exact _bA c f e hd'_eq hp'_eq hq'_eq hr'_eq
     h2kr' (hD_part.trans b) hcpq a hC_fin hP_fin hQ_fin hleaves
 · simp only [↓reduceIte] at b ⊢
   have a5:D.card=1:=by rw [b];simp
   rw [a5] at hd'_eq hr'_eq h2kr' hleaves;rw [b] at a
   exact _bI f e hd'_eq hp'_eq hq'_eq hr'_eq
     h2kr' (hD_part.trans b) hcpq a hC_fin hP_fin hQ_fin hleaves
private lemma _b2 {α : Type*} {B C b c : α} (h:({B,C}:Multiset α)={b,c}):(B=b∧C=c)∨(B=c∧C=b):=by
 have hB:B ∈ ({b,c}:Multiset α):=by rw [← h];simp
 simp only [insert_eq_cons,mem_cons,mem_singleton] at hB;rcases hB with rfl|rfl
 · exact Or.inl ⟨rfl,singleton_inj.mp (_a2 h)⟩
 · have h':B::ₘ{C}=B::ₘ{b}:=h.trans (pair_comm b B);exact Or.inr ⟨rfl,singleton_inj.mp (_a2 h')⟩
private lemma _cX {d:ℕ} {a:Multiset ℕ} (ha:Branch d a) (hr3:(a.filter (3≤ ·)).card=0):a=Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1∧a.card=a.count 2+a.count 1∧d=2*a.count 2+a.count 1:=by
 have e:∀ x ∈ a,0< x:=fun x hx=>ha.1 x hx
 have b:∀ x ∈ a,x≤2:=by
  intro x hx;by_contra hgt
  have f:x ∈ a.filter (3≤ ·):=Multiset.mem_filter.mpr ⟨hx,by omega⟩
  have:=card_pos.mpr (_y f);omega
 have h12:=_aE e b
 have c:=_ck e (fun x hx=>by have:=b x hx;omega)
 have g:a.count 3=0:=count_eq_zero.mpr (fun h3=>by have:=b 3 h3;omega)
 rw [g,replicate_zero,add_zero] at c
 exact ⟨by rw [add_comm] at c;exact c,by omega,by rw [← ha.2.1];omega⟩
private lemma _cY {d f:ℕ} {a:Multiset ℕ} (ha:Branch d a) (hr3:(a.filter (3≤ ·)).card=1) (e:f ∈ a) (n:3≤ f):a=f::ₘ(Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1)∧a.card=1+a.count 2+a.count 1∧d=f+2*a.count 2+a.count 1:=by
 have k:∀ x ∈ a,0< x:=fun x hx=>ha.1 x hx;have ha':=a.erase f;have b:f::ₘa.erase f=a:=cons_erase e
 have g:a.filter (3≤ ·)=f::ₘ(a.erase f).filter (3≤ ·):=by
  conv_lhs=>rw [← b]
  rw [filter_cons_of_pos _ n]
 have i:((a.erase f).filter (3≤ ·)).card=0:=by have:=congrArg Multiset.card g;simp only [card_cons] at this;omega
 have h:∀ x ∈ a.erase f,x≤2:=by
  intro x hx;by_contra hgt
  have l:x ∈ (a.erase f).filter (3≤ ·):=Multiset.mem_filter.mpr ⟨hx,by omega⟩
  have:=card_pos.mpr (_y l);omega
 have c:∀ x ∈ a.erase f,0< x:=fun x hx=>k x (mem_of_mem_erase hx);have h12:=_aE c h
 have j:=_ck c (fun x hx=>by have:=h x hx;omega)
 have o:(a.erase f).count 3=0:=count_eq_zero.mpr (fun h3=>by have:=h 3 h3;omega)
 rw [o,replicate_zero,add_zero] at j
 have p:(a.erase f).count 1=a.count 1:=count_erase_of_ne (by omega) _
 have q:(a.erase f).count 2=a.count 2:=count_erase_of_ne (by omega) _
 have m:a.card=1+(a.erase f).card:=by have:=congrArg Multiset.card b;simp only [card_cons] at this;omega
 have hsum:d=f+(a.erase f).sum:=by have:=congrArg Multiset.sum b;simp only [sum_cons,ha.2.1] at this;omega
 exact ⟨by conv_lhs=>rw [← b,j,p,q,add_comm],by omega,by omega⟩
private lemma _d1 {d W1 p q:ℕ} {B:Multiset ℕ} (hB:Branch d B) (hr3:(B.filter (2≤ ·)).card=3) (s:W1 ∈ B) (hp:p ∈ B.erase W1) (hq:q ∈ (B.erase W1).erase p) (h:2≤ W1) (k:2≤ p) (l:2≤ q):B=W1::ₘp::ₘq::ₘMultiset.replicate (B.count 1) 1∧B.card=3+B.count 1∧d=W1+p+q+B.count 1:=by
 have m:∀ x ∈ B,1≤ x:=fun x hx=>hB.1 x hx;set g:=((B.erase W1).erase p).erase q
 have a:W1::ₘp::ₘq::ₘg=B:=by rw [cons_erase hq,cons_erase hp,cons_erase s]
 have o:=_bs m
 have b:g.card=B.count 1:=by have:=congrArg Multiset.card a;simp only [card_cons] at this;omega
 have j:g.count 1=B.count 1:=by
  simp only [g,count_erase_of_ne (by omega:(1:ℕ)≠ q),
   count_erase_of_ne (by omega:(1:ℕ)≠ p),
   count_erase_of_ne (by omega:(1:ℕ)≠ W1)]
 have c:∀ x ∈ g,x=1:=by
  intro x hx;by_contra hne
  have n:(B.filter (2≤ ·)).card=3+(g.filter (2≤ ·)).card:=by
   conv_lhs=>rw [← a]
   rw [filter_cons_of_pos (p:=(2≤ ·)) _ h,
    filter_cons_of_pos (p:=(2≤ ·)) _ k,
    filter_cons_of_pos (p:=(2≤ ·)) _ l]
   simp only [card_cons];omega
  have hx1:1≤ x:=m x (by rw [← a];simp [hx])
  have i:x ∈ g.filter (2≤ ·):=Multiset.mem_filter.mpr ⟨hx,by omega⟩
  have:=card_pos.mpr (_y i);omega
 have e:g=Multiset.replicate (B.count 1) 1:=by rw [← b];exact _h c
 have f:B=W1::ₘp::ₘq::ₘMultiset.replicate (B.count 1) 1:=by rw [e] at a;exact a.symm
 have r:d=W1+p+q+B.count 1:=by have:=congrArg Multiset.sum f;simp only [hB.2.1,sum_cons,sum_replicate,smul_eq_mul,mul_one] at this;omega
 exact ⟨f,by omega,r⟩
private lemma _ca {d h W1 p q u1 k2 p0 r2 V v2:ℕ} {a B C M D ep eq:Multiset ℕ} (bd:1≤ h) (a4:∀ x ∈ C,1≤ x) (a5:C.sum=d) (ak:a.card+B.card+C.card+2*h=d+2) (b0:a=Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1) (v:a.card=a.count 2+a.count 1) (b1:d=2*a.count 2+a.count 1) (b2:B=W1::ₘp::ₘq::ₘMultiset.replicate (B.count 1) 1) (ae:B.card=3+B.count 1) (al:d=W1+p+q+B.count 1) (c:3≤ W1) (_hp2:2≤ p) (_hq2:2≤ q) (f:u1≤ B.count 1) (_hk2_1:1≤ k2) (ba:ep+eq≤ M) (am:1≤(M - (ep+eq)).card) (af:∀ x ∈ M - (ep+eq),2≤ x) (w:M.card+(B.count 1 - u1)=k2) (g:M.sum=p0+q+(B.count 1 - u1)) (ag:2*k2+r2=M.sum) (a6:ep.sum - ep.card+(eq.sum - eq.card)+(D - (ep+eq)).card≤ r2) (an:r2 - (ep.sum - ep.card+(eq.sum - eq.card))≤(M - (ep+eq)).sum - 2*(M - (ep+eq)).card) (a0:((M - (ep+eq)).filter Odd).card+2*((D - (ep+eq)).filter Even).card≤ r2 - (ep.sum - ep.card+(eq.sum - eq.card))+ep.card+eq.card) (ao:(M - (ep+eq)).card+ep.sum+ep.card≤ p0) (ap:(M - (ep+eq)).card+eq.sum+eq.card≤ q) (bb:D=0) (b7:3≤ p) (i:p0=p - 1) (j:k2< a.count 2) (l:r2≤ a.count 1) (b8:V ∈ C) (a7:v2< V) (b3:2≤ v2) (m:3≤ V - v2) (aq:v2 ∈ M - (ep+eq)) (b4:v2 ∈ M) (o:M - {v2}≤ C.erase V):∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=B∧fullCycleType z=C∧x*y*z=1∧Transitive x y z:=by
 set u2:=B.count 1 - u1;set d2:=M.sum;set d1:=d - d2
 have ar:∀ x ∈ M,1≤ x:=by
   intro x hx
   by_cases bc:x=v2
   · clear * - bc b3;omega
   · have:x ∈ M - {v2}:=by
      have b5:({v2}:Multiset ℕ).count x=0:=count_eq_zero.mpr (by simp [bc])
      rw [← count_pos,count_sub,b5,Nat.sub_zero];exact count_pos.mpr hx
     exact a4 x (mem_of_mem_erase (mem_of_le o this))
 have as:(D - (ep+eq)).card=0:=by simp [bb]
 have au:((D - (ep+eq)).filter Even).card=0:=by simp [bb]
 rw [as,add_zero] at a6;rw [au,mul_zero,add_zero] at a0
 rcases _b5 (d:=d2) (p:=p0) (q:=q) (u:=u2) (k:=k2) (r:=r2)
   (M:=M) (E:=ep) (F:=eq)
   ba ar am af w g rfl ag a6 an a0 ao ap with
   ⟨C_fin,P_fin,Q_fin,hC_fin,hP_fin,hQ_fin,hleaves⟩
 have a8:v2 ∈ C_fin:=mem_coe.mp (hC_fin.symm ▸ aq);have a9:=_bu a8 hleaves
 have ah:(d2 - r2) / 2=k2:=by clear * - ag;omega
 have av:((C_fin ++ P_fin ++ Q_fin:List ℕ):Multiset ℕ)=M:=by
   rw [← coe_add,← coe_add,hC_fin,hP_fin,hQ_fin]
   calc (M - (ep+eq))+ep+eq=ep+eq+(M - (ep+eq)):=by ac_rfl
     _=M:=add_tsub_cancel_of_le ba
 have n:M=v2::ₘ(M - {v2}):=by have h1:({v2}:Multiset ℕ)≤ M:=singleton_le.mpr b4;simpa only [singleton_add] using (add_tsub_cancel_of_le h1).symm
 rw [ah,av,n] at a9;set ai:=Multiset.replicate (a.count 2 - k2 - 1) 2+Multiset.replicate (a.count 1 - r2) 1;set az:=C.erase V - (M - {v2});have e:(M - {v2})+az=C.erase V:=add_tsub_cancel_of_le o
 have b:d1=1+W1+u1:=by clear * - al g i b7 f;omega
 have aa:ai.sum=d1 - 2:=by simp only [ai,sum_add,sum_replicate,smul_eq_mul];clear * - b1 ag j l b c;omega
 have a2:ai.card=a.card - k2 - r2 - 1:=by simp only [ai,card_add,card_replicate];clear * - v j l;omega
 have a1:V≤ d:=by have:=le_sum_of_mem b8;clear * - this a5;omega
 have s:(M - {v2}).card+1=M.card:=by have:=congrArg Multiset.card n;simp only [card_cons] at this;clear * - this;omega
 have t:(M - {v2}).sum+v2=d2:=by have:=congrArg Multiset.sum n;simp only [sum_cons] at this;clear * - this;omega
 have a3:az.card+(M - {v2}).card+1=C.card:=by have h1:=congrArg Multiset.card e;have h2:=congrArg Multiset.card (cons_erase b8);simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
 have ab:az.sum+(M - {v2}).sum=d - V:=by have h1:=congrArg Multiset.sum e;have h2:=congrArg Multiset.sum (cons_erase b8);simp only [sum_add,sum_cons,a5] at h1 h2;clear * - h1 h2 a1;omega
 have ac:_J (d1 - 1) W1 (1::ₘai) ((V - v2 - 1)::ₘaz) 1 (V - v2 - 1):=by
   apply _bb (h:=h) bd (by clear * - c;omega) (by clear * - b c;omega)
     le_rfl (by clear * - m;omega) (by clear * - m;omega)
   · intro x hx;simp only [ai,mem_add,mem_replicate] at hx
     rcases hx with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
   · intro y hy;exact a4 y (mem_of_mem_erase (mem_of_le (sub_le_self _ _) hy))
   · clear * - aa b c;omega
   · clear * - ab t a1 a7 m b c;omega
   · simp only [card_cons];clear * - a2 a3 s w ak ae v b1 al ag g i b7 f j l c;omega
 have ad:=_cA ac
 have aj:_aN d1 (2::ₘai) (1::ₘ(W1::ₘMultiset.replicate u1 1))
     ((V - v2)::ₘaz) 1 (V - v2):=by
   have b6:d1 - 1+1=d1:=by clear * - b c;omega
   have aw:d1 - 1 - W1=u1:=by clear * - b c;omega
   have ax:V - v2 - 1+1=V - v2:=by clear * - m;omega
   rw [aw,ax] at ad;exact _cR b6 ad
 rcases _bW aj a9 with ⟨x,y,z,bg,bh,bi,b9,bj⟩
 refine _aZ (by clear * - al g i b7 f;omega:d1+d2=d)
   ⟨x,y,z,?_,?_,?_,b9,bj⟩
 · rw [bg,b0]
   have be:2::ₘMultiset.replicate (a.count 2 - k2 - 1) 2+Multiset.replicate k2 2 =
      Multiset.replicate (a.count 2) 2:=by
     rw [← replicate_succ,← replicate_add];congr 1;clear * - j;omega
   have bf:Multiset.replicate (a.count 1 - r2) 1+Multiset.replicate r2 1 =
      Multiset.replicate (a.count 1) 1:=by
     rw [← replicate_add];congr 1;clear * - l;omega
   calc (2::ₘai)+(Multiset.replicate k2 2+Multiset.replicate r2 1)
      = (2::ₘMultiset.replicate (a.count 2 - k2 - 1) 2+Multiset.replicate k2 2) +
       (Multiset.replicate (a.count 1 - r2) 1+Multiset.replicate r2 1):=by simp only [ai,← singleton_add];abel
     _=Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1:=by rw [be,bf]
 · rw [bh,b2,show 1+p0=p by clear * - i b7;omega]
   have ay:Multiset.replicate u1 1+Multiset.replicate u2 1=Multiset.replicate (B.count 1) 1:=by rw [← replicate_add];congr 1;clear * - f;omega
   calc p::ₘ(W1::ₘMultiset.replicate u1 1+(q::ₘMultiset.replicate u2 1))
      = W1::ₘp::ₘq::ₘ(Multiset.replicate u1 1+Multiset.replicate u2 1):=by simp only [← singleton_add];abel
     _=W1::ₘp::ₘq::ₘMultiset.replicate (B.count 1) 1:=by rw [ay]
 · rw [bi,show V - v2+v2=V by clear * - a7;omega,add_comm az,e,cons_erase b8]
private lemma _cs {d h W1 p q u1 k2 p0 r2 V1 V2 L1 L2:ℕ} {a B C M D ep eq:Multiset ℕ} (bz:1≤ h) (af:∀ x ∈ C,1≤ x) (az:C.sum=d) (b0:a.card+B.card+C.card+2*h=d+2) (be:a=Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1) (a9:a.card=a.count 2+a.count 1) (bl:d=2*a.count 2+a.count 1) (bf:B=W1::ₘp::ₘq::ₘMultiset.replicate (B.count 1) 1) (ap:B.card=3+B.count 1) (b1:d=W1+p+q+B.count 1) (_hp2:2≤ p) (_hq2:2≤ q) (w:u1≤ B.count 1) (_hk2_1:1≤ k2) (c1:ep+eq≤ M) (b2:1≤(M - (ep+eq)).card) (aq:∀ x ∈ M - (ep+eq),2≤ x) (ar:∀ x ∈ D - (ep+eq),3≤ x) (aa:M.card+(B.count 1 - u1)=k2) (a0:M.sum=p0+q+(B.count 1 - u1)) (bg:2*k2+r2=M.sum) (b3:ep.sum - ep.card+(eq.sum - eq.card)+(D - (ep+eq)).card≤ r2) (b4:r2 - (ep.sum - ep.card+(eq.sum - eq.card))≤(M - (ep+eq)).sum - 2*(M - (ep+eq)).card) (as:((M - (ep+eq)).filter Odd).card+2*((D - (ep+eq)).filter Even).card≤ r2 - (ep.sum - ep.card+(eq.sum - eq.card))+ep.card+eq.card) (b5:(M - (ep+eq)).card+ep.sum+ep.card≤ p0) (b6:(M - (ep+eq)).card+eq.sum+eq.card≤ q) (o:p0=p) (a1:k2+2≤ a.count 2) (ab:2≤ r2) (a2:r2≤ a.count 1+2) (e:4≤ W1) (ag:W1+u1=2*(a.count 2 - 2 - k2)+(a.count 1+4 - r2)) (bm:V1 ∈ C) (bn:V2 ∈ C.erase V1) (ah:L1< V1) (ai:L2< V2) (ax:2≤ L1) (ay:2≤ L2) (a5:2≤ V1 - L1) (a6:2≤ V2 - L2) (n:D={L1,L2}) (au:D≤ M) (a3:M - D≤(C.erase V1).erase V2) (b7:2≤ h∨r2< a.count 1+2∨V1 - L1=2∨V2 - L2=2∨1 ∈ (C.erase V1).erase V2 - (M - D)):∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=B∧fullCycleType z=C∧x*y*z=1∧Transitive x y z:=by
 set u2:=B.count 1 - u1;set d2:=M.sum;set d1:=d - d2
 have b8:∀ x ∈ M,1≤ x:=by
   intro x hx
   by_cases bk:x ∈ D
   · rw [n] at bk;simp only [insert_eq_cons,mem_cons,mem_singleton] at bk
     rcases bk with rfl|rfl <;> (clear * - ax ay;omega)
   · have:x ∈ M - D:=by rw [← count_pos,count_sub,count_eq_zero.mpr bk];exact count_pos.mpr hx
     exact af x (mem_of_mem_erase (mem_of_mem_erase (mem_of_le a3 this)))
 have b9:=_aT (d:=d2) (p:=p) (q:=q) (u:=u2) (k:=k2) (r:=r2)
   (L₁:=L1) (L₂:=L2) (M:=M) (D:=D) (E:=ep) (F:=eq) false
   (by simpa using n) (by simpa using ax) ay (by rwa [← n])
   c1 b8 b2 aq ar aa (by rw [← o];exact a0) rfl bg
   b3 b4 as (by rw [← o];exact b5) b6
 simp only [false_eq_true,↓reduceIte] at b9
 have ba:Multiset.replicate k2 2+Multiset.replicate r2 1 =
     1::ₘ1::ₘ(Multiset.replicate k2 2+Multiset.replicate (r2 - 2) 1):=by
   have h1:Multiset.replicate r2 1=1::ₘ1::ₘMultiset.replicate (r2 - 2) 1:=by rw [← replicate_succ,← replicate_succ];congr 1;clear * - ab;omega
   rw [h1];simp only [← singleton_add];abel
 have f:M=L1::ₘL2::ₘ(M - D):=by
   calc M=D+(M - D):=(add_tsub_cancel_of_le au).symm
     _=({L1,L2}:Multiset ℕ)+(M - D):=by rw [n]
     _=L1::ₘL2::ₘ(M - D):=by simp only [insert_eq_cons,cons_add,singleton_add]
 rw [ba,f] at b9;set b:=Multiset.replicate (a.count 2 - 2 - k2) 2+Multiset.replicate (a.count 1+2 - r2) 1;set t:=(C.erase V1).erase V2 - (M - D);have s:(M - D)+t=(C.erase V1).erase V2:=add_tsub_cancel_of_le a3
 have c:d1=W1+u1:=by clear * - b1 a0 o w;omega
 have l:b.sum=d1 - 2:=by simp only [b,sum_add,sum_replicate,smul_eq_mul];clear * - ag c e a1 a2;omega
 have a7:b.card=a.card - k2 - r2:=by simp only [b,card_add,card_replicate];clear * - a9 a1 a2 ab;omega
 have aj:(M - D).card+2=M.card:=by have:=congrArg Multiset.card f;simp only [card_cons] at this;clear * - this;omega
 have av:(M - D).sum+L1+L2=d2:=by have:=congrArg Multiset.sum f;simp only [sum_cons] at this;clear * - this;omega
 have m:V1::ₘV2::ₘ((C.erase V1).erase V2)=C:=by rw [cons_erase bn,cons_erase bm]
 have a8:t.card+(M - D).card+2=C.card:=by have h1:=congrArg Multiset.card s;have h2:=congrArg Multiset.card m;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
 have ae:t.sum+(M - D).sum+V1+V2=d:=by have h1:=congrArg Multiset.sum s;have h2:=congrArg Multiset.sum m;simp only [sum_add,sum_cons,az] at h1 h2;clear * - h1 h2;omega
 set c0:=(V1 - L1 - 1)::ₘ(V2 - L2 - 1)::ₘt
 have ac:c0.sum=d1 - 2:=by simp only [c0,sum_cons];clear * - ae av ah ai a5 a6 c e;omega
 have ak:c0.card+M.card=C.card+2:=by simp only [c0,card_cons];clear * - a8 aj;omega
 have v:∀ x ∈ b,1≤ x:=by
   intro x hx;simp only [b,mem_add,mem_replicate] at hx
   rcases hx with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
 have ad:∀ y ∈ c0,1≤ y:=by
   intro y hy;simp only [c0,mem_cons] at hy;rcases hy with rfl|rfl|hy
   · clear * - a5;omega
   · clear * - a6;omega
   · exact af y (mem_of_mem_erase (mem_of_mem_erase (mem_of_le (sub_le_self _ _) hy)))
 have a4:b≠0:=by
   intro h0;have:b.sum=0:=by rw [h0];simp
   clear * - this l c e;omega
 have al:c0≠0:=by simp [c0]
 have bb:b.card+c0.card+2*(h - 1)=(W1 - 2)+1:=by clear * - a7 ak b0 a9 ap aa bl b1 bg a0 o w a1 ab a2 e bz;omega
 have am:_aL (d1 - 2) (W1 - 2) b c0:=by
   by_cases bq:2≤ h
   · exact _ae (h - 1) (by clear * - bq;omega) (by clear * - e;omega)
      (by clear * - c e;omega) a4 al v ad l ac bb
   · have an:h=1:=by clear * - bz bq;omega
     have bh:(b+c0).gcd=1:=by
      apply _M;rw [mem_add];rcases b7 with h2|bi|br|bs|c6
      · exfalso;clear * - bq h2;omega
      · exact Or.inl (mem_add.mpr (Or.inr (mem_replicate.mpr ⟨by clear * - bi;omega,rfl⟩)))
      · exact Or.inr (by simp [c0,br])
      · exact Or.inr (by simp [c0,bs])
      · exact Or.inr (by simp [c0,c6])
     have bc:(b+c0).gcd*(b.card+c0.card - 1)≤ d1 - 2:=by rw [bh,one_mul];clear * - bb an c e;omega
     have c2:_Z (d1 - 2) b c0 :=
      _L (b.card+c0.card) rfl a4 al
        v ad l ac bc
     exact _S rfl (by clear * - bb an;omega) (_a5 c2)
 have c3:∃ x y z:Perm (Fin (d1 - 2)),
     x*y*z=1∧Transitive x y z ∧
     fullCycleType x=b ∧
     fullCycleType y=(W1 - 2)::ₘMultiset.replicate (d1 - W1) 1 ∧
     fullCycleType z=(V1 - L1 - 1)::ₘ(V2 - L2 - 1)::ₘt:=by
   rcases am with ⟨x0,y0,z0,bj,bt,bu,bv,bw⟩
   have ao:y0⁻¹ * x0⁻¹ * z0⁻¹ = 1:=by
     calc y0⁻¹ * x0⁻¹ * z0⁻¹ = (z0*(x0*y0))⁻¹ := by group
      _=(z0*(x0*y0*z0)*z0⁻¹)⁻¹ := by group
      _=1:=by rw [bj];group
   have aw:Transitive y0⁻¹ x0⁻¹ z0⁻¹ := by
     have bo:Subgroup.closure ({x0,y0,z0}:Set (Perm (Fin (d1 - 2)))) ≤
        Subgroup.closure ({y0⁻¹,x0⁻¹,z0⁻¹}:Set (Perm (Fin (d1 - 2)))):=by
      rw [closure_le];intro g hg;simp only [mem_insert_iff,mem_singleton_iff] at hg;rcases hg with rfl|rfl|rfl
      · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:g⁻¹ ∈ ({y0⁻¹,g⁻¹,z0⁻¹}:Set (Perm (Fin (d1 - 2))))))
      · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:g⁻¹ ∈ ({g⁻¹,x0⁻¹,z0⁻¹}:Set (Perm (Fin (d1 - 2))))))
      · simpa using Subgroup.inv_mem _
         (subset_closure (by simp:g⁻¹ ∈ ({y0⁻¹,x0⁻¹,g⁻¹}:Set (Perm (Fin (d1 - 2))))))
     intro i j;rcases bt i j with ⟨g,hg,c7⟩;exact ⟨g,bo hg,c7⟩
   exact ⟨y0⁻¹,x0⁻¹,z0⁻¹,ao,aw,
     by rw [_z,bv],
     by rw [_z,bu,show d1 - 2 - (W1 - 2)=d1 - W1 by clear * - c e;omega],
     by rw [_z,bw]⟩
 have bp:=_cB e (by clear * - c e;omega) a5 a6 c3
 rcases _cu bp b9 with ⟨x,y,z,c8,c9,ca,bx,cb⟩
 refine _aZ (by clear * - b1 a0 o w;omega:d1+d2=d)
   ⟨x,y,z,?_,?_,?_,bx,cb⟩
 · rw [c8,be]
   have c4:2::ₘ2::ₘ(Multiset.replicate (a.count 2 - 2 - k2) 2+Multiset.replicate k2 2) =
      Multiset.replicate (a.count 2) 2:=by
     rw [← replicate_add,← replicate_succ,← replicate_succ]
     congr 1;clear * - a1;omega
   have c5:Multiset.replicate (a.count 1+2 - r2) 1+Multiset.replicate (r2 - 2) 1 =
      Multiset.replicate (a.count 1) 1:=by
     rw [← replicate_add];congr 1;clear * - ab a2;omega
   calc (1+1)::ₘ(1+1)::ₘ(b+(Multiset.replicate k2 2+Multiset.replicate (r2 - 2) 1))
      = (2::ₘ2::ₘ(Multiset.replicate (a.count 2 - 2 - k2) 2+Multiset.replicate k2 2)) +
        (Multiset.replicate (a.count 1+2 - r2) 1+Multiset.replicate (r2 - 2) 1):=by simp only [b,← singleton_add];abel
     _=Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1:=by rw [c4,c5]
 · rw [c9,bf,show d1 - W1=u1 by clear * - c;omega]
   have bd:Multiset.replicate u1 1+Multiset.replicate u2 1=Multiset.replicate (B.count 1) 1:=by rw [← replicate_add];congr 1;clear * - w;omega
   calc (W1::ₘMultiset.replicate u1 1)+(p::ₘq::ₘMultiset.replicate u2 1)
      = W1::ₘp::ₘq::ₘ(Multiset.replicate u1 1+Multiset.replicate u2 1):=by simp only [← singleton_add];abel
     _=W1::ₘp::ₘq::ₘMultiset.replicate (B.count 1) 1:=by rw [bd]
 · rw [ca,show V1 - L1+L1=V1 by clear * - ah;omega,
     show V2 - L2+L2=V2 by clear * - ai;omega,add_comm t,s,m]
private lemma _cg {d h:ℕ} {a b c:Multiset ℕ}
   (an:1≤ h) (ha:Branch d a) (hb:Branch d b) (hc:Branch d c)
   (hrh:a.card+b.card+c.card+2*h=d+2)
   (ap:(a.filter (3≤ ·)).card=0)
   (ah:∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={b,c}∧(B.filter (2≤ ·)).card=3 ∧
     ∃ W1 ∈ B,∃ p ∈ B.erase W1,∃ q ∈ (B.erase W1).erase p,3≤ W1∧2≤ p∧2≤ q ∧
     ∃ u1≤ B.count 1,∃ k2,1≤ k2∧∃ M D ep eq:Multiset ℕ,
     let u2:=B.count 1 - u1;let cf:=M - (ep+eq);let dc:=D - (ep+eq);
     let rs:=ep.sum - ep.card+(eq.sum - eq.card);
     ∃ p0 r2,ep+eq≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
     M.card+u2=k2∧M.sum=p0+q+u2∧2*k2+r2=M.sum ∧
     rs+dc.card≤ r2∧r2 - rs≤ cf.sum - 2*cf.card ∧
     (cf.filter Odd).card+2*(dc.filter Even).card≤ r2 - rs+ep.card+eq.card ∧
     cf.card+ep.sum+ep.card≤ p0∧cf.card+eq.sum+eq.card≤ q ∧
     ((D=0∧3≤ p∧p0=p - 1∧k2< a.count 2∧r2≤ a.count 1 ∧
       ∃ V ∈ C,∃ v2< V,2≤ v2∧3≤ V - v2∧v2 ∈ cf∧v2 ∈ M∧M - {v2}≤ C.erase V) ∨
      (p0=p∧k2+2≤ a.count 2∧2≤ r2∧r2≤ a.count 1+2 ∧
       4≤ W1∧W1+u1=2*(a.count 2 - 2 - k2)+(a.count 1+4 - r2) ∧
       ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1< V1,∃ L2< V2,
       2≤ L1∧2≤ L2∧2≤ V1 - L1∧2≤ V2 - L2∧D={L1,L2}∧D≤ M ∧
       M - D≤(C.erase V1).erase V2 ∧
       (2≤ h∨r2< a.count 1+2∨V1 - L1=2∨V2 - L2=2∨1 ∈ (C.erase V1).erase V2 - (M - D))))) :
   ∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x*y*z=1∧Transitive x y z:=by
 rcases ah with ⟨B,C,g,aj,W1,ak,p,aq,q,ar,ab,al,am, u1,s,k2,a3,M,D,ep,eq,p0,r2,ao,t,k,a2, l,u,ac,v,w,m,a0,a1,a6⟩
 have e:Branch d B∧Branch d C:=by
   rcases _b2 g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact ⟨hb,hc⟩
   · exact ⟨hc,hb⟩
 have r:a.card+B.card+C.card+2*h=d+2:=by rcases _b2 g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
 have ai:(∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=B∧fullCycleType z=C∧x*y*z=1∧Transitive x y z) →
     ∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x*y*z=1∧Transitive x y z:=by
   intro hr;rcases _b2 g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact hr
   · exact _aA hr
 apply ai;rcases _cX ha ap with ⟨a4,n,ad⟩
 rcases _d1 e.1 aj ak aq ar (by omega) al am with ⟨a5,o,ae⟩
 rcases a6 with ⟨as,au,i,a7,j,V,av,v2,a8,af,a9, aa,ag,f⟩ |
   ⟨i,hk2_le,hr2_2,j,hW1_4,hW1u1_eq,V1,hV1C,V2,hV2C,L1,hL1_lt,L2,hL2_lt, hL1_2,hL2_2,hVL1_2,hVL2_2,hD_pair,hD_le_M,f,hguard⟩
 · exact _ca an e.2.1 e.2.2.1 r a4 n ad
     a5 o ae ab al am s a3 ao t k l u ac
     v w m a0 a1 as au i a7 j av a8 af a9
     aa ag f
 · exact _cs an e.2.1 e.2.2.1 r a4 n ad
     a5 o ae al am s a3 ao t k a2 l u ac
     v w m a0 a1 i hk2_le hr2_2 j hW1_4 hW1u1_eq
     hV1C hV2C hL1_lt hL2_lt hL1_2 hL2_2 hVL1_2 hVL2_2 hD_pair hD_le_M f hguard
private lemma _cb {d h f p q u k r W V v:ℕ} {a B C M D E F:Multiset ℕ} (b7:1≤ h) (af:∀ x ∈ B,1≤ x) (ag:B.sum=d) (a0:∀ x ∈ C,1≤ x) (ah:C.sum=d) (ai:a.card+B.card+C.card+2*h=d+2) (au:a=f::ₘ(Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1)) (ab:a.card=1+a.count 2+a.count 1) (ac:d=f+2*a.count 2+a.count 1) (b8:3≤ f) (b9:2≤ p) (ba:2≤ q) (av:u≤ B.count 1) (_hk1:1≤ k) (b4:E+F≤ M) (aj:1≤(M - (E+F)).card) (ad:∀ x ∈ M - (E+F),2≤ x) (n:M.card+u=k) (a1:M.sum=p+q+u) (a2:2*k+r=M.sum) (a3:E.sum - E.card+(F.sum - F.card)+(D - (E+F)).card≤ r) (ak:r - (E.sum - E.card+(F.sum - F.card))≤(M - (E+F)).sum - 2*(M - (E+F)).card) (o:((M - (E+F)).filter Odd).card+2*((D - (E+F)).filter Even).card≤ r - (E.sum - E.card+(F.sum - F.card))+E.card+F.card) (al:(M - (E+F)).card+E.sum+E.card≤ p) (am:(M - (E+F)).card+F.sum+F.card≤ q) (b5:D=0) (i:k=a.count 2) (a4:r≤ a.count 1) (bb:W ∈ B) (b0:q ∈ B.erase W) (b:p< W) (b1:V ∈ C) (a5:v< V) (bc:2≤ v) (aw:3≤ W - p+(V - v)) (ax:v ∈ M - (E+F)) (b2:v ∈ M) (j:M - {v}≤ C.erase V):∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=B∧fullCycleType z=C∧x*y*z=1∧Transitive x y z:=by
 set d2:=M.sum;set d1:=d - d2
 have an:∀ x ∈ M,1≤ x:=by
   intro x hx
   by_cases b6:x=v
   · clear * - b6 bc;omega
   · have:x ∈ M - {v}:=by
      have ay:({v}:Multiset ℕ).count x=0:=count_eq_zero.mpr (by simp [b6])
      rw [← count_pos,count_sub,ay,Nat.sub_zero];exact count_pos.mpr hx
     exact a0 x (mem_of_mem_erase (mem_of_le j this))
 have ao:(D - (E+F)).card=0:=by simp [b5]
 have ap:((D - (E+F)).filter Even).card=0:=by simp [b5]
 rw [ao,add_zero] at a3;rw [ap,mul_zero,add_zero] at o
 rcases _b5 (d:=d2) (p:=p) (q:=q) (u:=u) (k:=k) (r:=r)
   (M:=M) (E:=E) (F:=F)
   b4 an aj ad n a1 rfl a2 a3 ak o al am with
   ⟨C_fin,P_fin,Q_fin,hC_fin,hP_fin,hQ_fin,hleaves⟩
 have ae:v ∈ C_fin:=mem_coe.mp (hC_fin.symm ▸ ax);have a6:=_bu ae hleaves
 have aq:(d2 - r) / 2=k:=by clear * - a2;omega
 have ar:((C_fin ++ P_fin ++ Q_fin:List ℕ):Multiset ℕ)=M:=by
   rw [← coe_add,← coe_add,hC_fin,hP_fin,hQ_fin]
   calc (M - (E+F))+E+F=E+F+(M - (E+F)):=by ac_rfl
     _=M:=add_tsub_cancel_of_le b4
 have e:M=v::ₘ(M - {v}):=by have h1:({v}:Multiset ℕ)≤ M:=singleton_le.mpr b2;simpa only [singleton_add] using (add_tsub_cancel_of_le h1).symm
 rw [aq,ar,e] at a6
 have s:Multiset.replicate u 1≤(B.erase W).erase q:=by
   rw [le_iff_count];intro x;rw [count_replicate]
   split_ifs with hx
   · subst hx
     rw [count_erase_of_ne (by clear * - ba;omega:(1:ℕ)≠ q),
      count_erase_of_ne (by clear * - b9 b;omega:(1:ℕ)≠ W)]
     exact av
   · exact Nat.zero_le _
 set as:=(B.erase W).erase q - Multiset.replicate u 1;set az:=C.erase V - (M - {v});have a7:Multiset.replicate u 1+as=(B.erase W).erase q:=add_tsub_cancel_of_le s;have c:(M - {v})+az=C.erase V:=add_tsub_cancel_of_le j
 have g:W::ₘq::ₘ(Multiset.replicate u 1+as)=B:=by rw [a7,cons_erase b0,cons_erase bb]
 have t:as.card+u+2=B.card:=by have:=congrArg Multiset.card g;simp only [card_cons,card_add,card_replicate] at this;clear * - this;omega
 have a8:as.sum+u+W+q=d:=by have:=congrArg Multiset.sum g;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,mul_one,ag] at this;clear * - this;omega
 have l:(M - {v}).card+1=M.card:=by have:=congrArg Multiset.card e;simp only [card_cons] at this;clear * - this;omega
 have m:(M - {v}).sum+v=d2:=by have:=congrArg Multiset.sum e;simp only [sum_cons] at this;clear * - this;omega
 have w:az.card+(M - {v}).card+1=C.card:=by have h1:=congrArg Multiset.card c;have h2:=congrArg Multiset.card (cons_erase b1);simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
 have a9:az.sum+(M - {v}).sum+V=d:=by have h1:=congrArg Multiset.sum c;have h2:=congrArg Multiset.sum (cons_erase b1);simp only [sum_add,sum_cons,ah] at h1 h2;clear * - h1 h2;omega
 have aa:_J d1 f ((W - p)::ₘas) ((V - v)::ₘaz) (W - p) (V - v):=by
   apply _bb (h:=h) b7 (by clear * - b8;omega)
     (by clear * - ac a2 i a4;omega) (by clear * - b;omega)
     (by clear * - a5;omega) aw
   · intro x hx;exact af x (mem_of_mem_erase (mem_of_mem_erase (mem_of_le (sub_le_self _ _) hx)))
   · intro y hy;exact a0 y (mem_of_mem_erase (mem_of_le (sub_le_self _ _) hy))
   · clear * - a8 a1 b;omega
   · clear * - a9 m a5;omega
   · simp only [card_cons];clear * - t w l n ai ab ac i;omega
 rcases _bW (_bp aa) a6 with
   ⟨x,y,z,be,bf,bg,b3,bh⟩
 refine _aZ (by clear * - ac a2 i a4;omega:d1+d2=d)
   ⟨x,y,z,?_,?_,?_,b3,bh⟩
 · rw [be,au]
   have bd:Multiset.replicate (d1 - f) 1+Multiset.replicate r 1 =
      Multiset.replicate (a.count 1) 1:=by
     rw [← replicate_add];congr 1;clear * - ac a2 i a4;omega
   calc (f::ₘMultiset.replicate (d1 - f) 1)+(Multiset.replicate k 2+Multiset.replicate r 1)
      = f::ₘ(Multiset.replicate k 2+(Multiset.replicate (d1 - f) 1+Multiset.replicate r 1)):=by simp only [← singleton_add];abel
     _=f::ₘ(Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1):=by rw [i,bd]
 · rw [bf,show W - p+p=W by clear * - b;omega]
   calc W::ₘ(as+(q::ₘMultiset.replicate u 1))
      = W::ₘq::ₘ(Multiset.replicate u 1+as):=by simp only [← singleton_add];abel
     _=B:=g
 · rw [bg,show V - v+v=V by clear * - a5;omega,add_comm az,c,cons_erase b1]
private lemma _cJ {d d1 d2 f p q u k r V1 V2 L1 L2 w:ℕ} {m:Bool} {a B C M B1 br c_rem:Multiset ℕ} (a2:a=f::ₘ(Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1)) (ab:3≤ f) (a4:1≤ k) (ac:m=true→4≤ f) (o:k=(if m then a.count 2 else a.count 2 - 1)) (e:(if m then 1 else 2)≤ r) (h:(if m then f - 2 else f - 1)+1≤ d1) (b:r+(d1 - (if m then f - 2 else f - 1))=(if m then a.count 1+2 else a.count 1+3)) (v:L1< V1) (a0:L2< V2) (i:d1+d2=d) (s:p::ₘq::ₘ(Multiset.replicate u 1+B1)=B) (j:w::ₘbr=B1) (c:M=L1::ₘL2::ₘ(M - {L1,L2})) (l:(M - {L1,L2})+c_rem=(C.erase V1).erase V2) (g:V1::ₘV2::ₘ((C.erase V1).erase V2)=C) (a1:_aB d1 ((if m then f - 2 else f - 1)::ₘ1::ₘMultiset.replicate (d1 - 1 - (if m then f - 2 else f - 1)) 1) (w::ₘbr) ((V1 - L1)::ₘ(V2 - L2)::ₘc_rem) (if m then f - 2 else f - 1) 1 (V1 - L1) (V2 - L2)) (t:_aB d2 (Multiset.replicate k 2+Multiset.replicate r 1) (p::ₘq::ₘMultiset.replicate u 1) M (if m then 2 else 1) 1 L1 L2):∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=B∧fullCycleType z=C∧x*y*z=1∧Transitive x y z:=by
 cases m
 · simp only [false_eq_true,↓reduceIte] at a1 t o e h b ⊢
   have n:Multiset.replicate k 2+Multiset.replicate r 1 =
      1::ₘ1::ₘ(Multiset.replicate k 2+Multiset.replicate (r - 2) 1):=by
     have h1:Multiset.replicate r 1=1::ₘ1::ₘMultiset.replicate (r - 2) 1:=by rw [← replicate_succ,← replicate_succ];congr 1;clear * - e;omega
     rw [h1];simp only [← singleton_add];abel
   rw [n,c] at t;rcases _cu a1 t with ⟨x,y,z,a7,a8,a9,a3,aa⟩;refine _aZ i ⟨x,y,z,?_,?_,?_,a3,aa⟩
   · rw [a7,a2]
     have a5:2::ₘMultiset.replicate k 2=Multiset.replicate (a.count 2) 2:=by rw [← replicate_succ];congr 1;clear * - o a4;omega
     have a6:Multiset.replicate (d1 - 1 - (f - 1)) 1+Multiset.replicate (r - 2) 1 =
       Multiset.replicate (a.count 1) 1:=by
      rw [← replicate_add];congr 1;clear * - b e h;omega
     calc (f - 1+1)::ₘ(1+1)::ₘ(Multiset.replicate (d1 - 1 - (f - 1)) 1 +
        (Multiset.replicate k 2+Multiset.replicate (r - 2) 1))
       = f::ₘ((2::ₘMultiset.replicate k 2) +
        (Multiset.replicate (d1 - 1 - (f - 1)) 1+Multiset.replicate (r - 2) 1)):=by rw [show f - 1+1=f by clear * - ab;omega];simp only [← singleton_add];abel
      _=f::ₘ(Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1):=by rw [a5,a6]
   · rw [a8,j]
     calc B1+(p::ₘq::ₘMultiset.replicate u 1)
       = p::ₘq::ₘ(Multiset.replicate u 1+B1):=by simp only [← singleton_add];abel
      _=B:=s
   · rw [a9,show V1 - L1+L1=V1 by clear * - v;omega,
      show V2 - L2+L2=V2 by clear * - a0;omega,add_comm c_rem,l,g]
 · have ad:4≤ f:=ac rfl;simp only [↓reduceIte] at a1 t o e h b ⊢
   have n:Multiset.replicate k 2+Multiset.replicate r 1 =
      2::ₘ1::ₘ(Multiset.replicate (k - 1) 2+Multiset.replicate (r - 1) 1):=by
     have h2:Multiset.replicate k 2=2::ₘMultiset.replicate (k - 1) 2:=by rw [← replicate_succ];congr 1;clear * - a4;omega
     have h1:Multiset.replicate r 1=1::ₘMultiset.replicate (r - 1) 1:=by rw [← replicate_succ];congr 1;clear * - e;omega
     rw [h2,h1];simp only [← singleton_add];abel
   rw [n,c] at t;rcases _cu a1 t with ⟨x,y,z,a7,a8,a9,a3,aa⟩;refine _aZ i ⟨x,y,z,?_,?_,?_,a3,aa⟩
   · rw [a7,a2]
     have a5:2::ₘMultiset.replicate (k - 1) 2=Multiset.replicate (a.count 2) 2:=by rw [← replicate_succ];congr 1;clear * - o a4;omega
     have a6:Multiset.replicate (d1 - 1 - (f - 2)) 1+Multiset.replicate (r - 1) 1 =
       Multiset.replicate (a.count 1) 1:=by
      rw [← replicate_add];congr 1;clear * - b e h;omega
     calc (f - 2+2)::ₘ(1+1)::ₘ(Multiset.replicate (d1 - 1 - (f - 2)) 1 +
        (Multiset.replicate (k - 1) 2+Multiset.replicate (r - 1) 1))
       = f::ₘ((2::ₘMultiset.replicate (k - 1) 2) +
        (Multiset.replicate (d1 - 1 - (f - 2)) 1+Multiset.replicate (r - 1) 1)):=by rw [show f - 2+2=f by clear * - ad;omega];simp only [← singleton_add];abel
      _=f::ₘ(Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1):=by rw [a5,a6]
   · rw [a8,j]
     calc B1+(p::ₘq::ₘMultiset.replicate u 1)
       = p::ₘq::ₘ(Multiset.replicate u 1+B1):=by simp only [← singleton_add];abel
      _=B:=s
   · rw [a9,show V1 - L1+L1=V1 by clear * - v;omega,
      show V2 - L2+L2=V2 by clear * - a0;omega,add_comm c_rem,l,g]
private lemma _ct {d h f p q u k r V1 V2 L1 L2 w:ℕ} {m:Bool}
  {a B C M D E F:Multiset ℕ}
  (bk:1≤ h) (az:∀ x ∈ B,1≤ x) (b0:B.sum=d)
  (ak:∀ x ∈ C,1≤ x) (b1:C.sum=d)
  (al:a.card+B.card+C.card+2*h=d+2)
  (bc:a=f::ₘ(Multiset.replicate (a.count 2) 2+Multiset.replicate (a.count 1) 1))
  (ae:a.card=1+a.count 2+a.count 1) (bd:d=f+2*a.count 2+a.count 1)
  (bl:3≤ f) (c3:2≤ p) (c4:2≤ q) (be:u≤ B.count 1) (bm:1≤ k)
  (c5:E+F≤ M) (b2:1≤(M - (E+F)).card)
  (au:∀ x ∈ M - (E+F),2≤ x) (av:∀ x ∈ D - (E+F),3≤ x)
  (a4:M.card+u=k) (l:M.sum=p+q+u) (bn:2*k+r=M.sum)
  (b3:E.sum - E.card+(F.sum - F.card)+(D - (E+F)).card≤ r)
  (b4:r - (E.sum - E.card+(F.sum - F.card))≤(M - (E+F)).sum - 2*(M - (E+F)).card)
  (aw:((M - (E+F)).filter Odd).card+2*((D - (E+F)).filter Even).card≤ r - (E.sum - E.card+(F.sum - F.card))+E.card+F.card)
  (b5:(M - (E+F)).card+E.sum+E.card≤ p)
  (b6:(M - (E+F)).card+F.sum+F.card≤ q)
  (c6:p ∈ B) (bo:q ∈ B.erase p)
  (bp:m=true→4≤ f)
  (aa:k=(if m then a.count 2 else a.count 2 - 1))
  (bf:(if m then 1 else 2)≤ r)
  (a5:(if m then f - 2 else f - 1)+1≤ d - M.sum)
  (ai:r+(d - M.sum - (if m then f - 2 else f - 1))=(if m then a.count 1+2 else a.count 1+3))
  (bq:V1 ∈ C) (bs:V2 ∈ C.erase V1) (c:L1< V1) (a6:L2< V2)
  (ad:(if m then 1 else 2)≤ L1) (ax:2≤ L2) (b:2≤ V2 - L2)
  (bg:D=(if m then {L2} else {L1,L2}))
  (af:({L1,L2}:Multiset ℕ)≤ M)
  (ab:M - {L1,L2}≤(C.erase V1).erase V2)
  (c7:w ∈ (B.erase p).erase q) (as:2≤ w) (ag:5≤ w+(V2 - L2))
  (b7:2≤ h∨u< B.count 1∨V1 - L1=1∨1 ∈ (C.erase V1).erase V2 - (M - {L1,L2})) :
  ∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=B∧fullCycleType z=C ∧
    x*y*z=1∧Transitive x y z:=by
 set d2:=M.sum;set d1:=d - d2;set p1:=if m then f - 2 else f - 1
 have b8:∀ x ∈ M,1≤ x:=by
  intro x hx
  by_cases bb:x ∈ ({L1,L2}:Multiset ℕ)
  · simp only [insert_eq_cons,mem_cons,mem_singleton] at bb;rcases bb with rfl|rfl
    · cases m <;> simp at ad <;> (clear * - ad;omega)
    · clear * - ax;omega
  · have:x ∈ M - {L1,L2}:=by rw [← count_pos,count_sub,count_eq_zero.mpr bb];exact count_pos.mpr hx
    exact ak x (mem_of_mem_erase (mem_of_mem_erase (mem_of_le ab this)))
 have bt:=_aT (d:=d2) (p:=p) (q:=q) (u:=u) (k:=k) (r:=r)
  (L₁:=L1) (L₂:=L2) (M:=M) (D:=D) (E:=E) (F:=F) m
  bg ad ax af c5 b8 b2 au av
  a4 l rfl bn b3 b4 aw b5 b6
 have e:M=L1::ₘL2::ₘ(M - {L1,L2}):=by have h1:=add_tsub_cancel_of_le af;simpa only [insert_eq_cons,cons_add,singleton_add] using h1.symm
 have aj:Multiset.replicate u 1≤(B.erase p).erase q:=by
  rw [le_iff_count];intro x;rw [count_replicate]
  split_ifs with hx
  · subst hx
    rw [count_erase_of_ne (by clear * - c4;omega:(1:ℕ)≠ q),
      count_erase_of_ne (by clear * - c3;omega:(1:ℕ)≠ p)]
    exact be
  · exact Nat.zero_le _
 set B1:=(B.erase p).erase q - Multiset.replicate u 1;have am:Multiset.replicate u 1+B1=(B.erase p).erase q:=add_tsub_cancel_of_le aj
 have a7:p::ₘq::ₘ(Multiset.replicate u 1+B1)=B:=by rw [am,cons_erase bo,cons_erase c6]
 have bh:w ∈ B1:=by
  rw [← count_pos,count_sub,count_replicate]
  have bu:(1:ℕ)≠ w:=by clear * - as;omega
  simp only [bu,↓reduceIte,tsub_zero];exact count_pos.mpr c7
 set br:=B1.erase w;have n:w::ₘbr=B1:=cons_erase bh;set c_rem:=(C.erase V1).erase V2 - (M - {L1,L2});have o:(M - {L1,L2})+c_rem=(C.erase V1).erase V2:=add_tsub_cancel_of_le ab
 have g:V1::ₘV2::ₘ((C.erase V1).erase V2)=C:=by rw [cons_erase bs,cons_erase bq]
 have ac:br.card+1+u+2=B.card:=by have h1:=congrArg Multiset.card a7;have h2:=congrArg Multiset.card n;simp only [card_cons,card_add,card_replicate] at h1 h2;clear * - h1 h2;omega
 have j:w+br.sum+u+p+q=d:=by have h1:=congrArg Multiset.sum a7;have h2:=congrArg Multiset.sum n;simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul,mul_one,b0] at h1 h2;clear * - h1 h2;omega
 have a2:(M - {L1,L2}).card+2=M.card:=by have:=congrArg Multiset.card e;simp only [card_cons] at this;clear * - this;omega
 have s:(M - {L1,L2}).sum+L1+L2=d2:=by have:=congrArg Multiset.sum e;simp only [sum_cons] at this;clear * - this;omega
 have t:c_rem.card+(M - {L1,L2}).card+2=C.card:=by have h1:=congrArg Multiset.card o;have h2:=congrArg Multiset.card g;simp only [card_add,card_cons] at h1 h2;clear * - h1 h2;omega
 have i:c_rem.sum+(M - {L1,L2}).sum+V1+V2=d:=by have h1:=congrArg Multiset.sum o;have h2:=congrArg Multiset.sum g;simp only [sum_add,sum_cons,b1] at h1 h2;clear * - h1 h2;omega
 have a8:2≤ p1:=by
  cases m
  · simp only [p1,false_eq_true,↓reduceIte];clear * - bl;omega
  · have bv:4≤ f:=bp rfl;simp only [p1,↓reduceIte];clear * - bv;omega
 have a1:((w - 1)::ₘbr).card+((V2 - L2 - 1)::ₘ(V1 - L1)::ₘc_rem).card+2*(h - 1)=p1+1:=by
  simp only [card_cons]
  cases m
  · simp only [p1,false_eq_true,↓reduceIte] at aa ⊢;clear * - al ae bd ac t a2 a4 aa bm bk bl;omega
  · have bv:4≤ f:=bp rfl;simp only [p1,↓reduceIte] at aa ⊢;clear * - al ae bd ac t a2 a4 aa bm bk bv;omega
 have ah:∀ x ∈ br,1≤ x:=fun x hx =>
  az x (mem_of_mem_erase (mem_of_mem_erase (mem_of_le (sub_le_self _ _) (mem_of_mem_erase hx))))
 have a3:∀ y ∈ c_rem,1≤ y:=fun y hy =>
  ak y (mem_of_mem_erase (mem_of_mem_erase (mem_of_le (sub_le_self _ _) hy)))
 have b9:_aN (d1 - 1) (p1::ₘMultiset.replicate (d1 - 1 - p1) 1)
    ((w - 1)::ₘbr) ((V2 - L2 - 1)::ₘ(V1 - L1)::ₘc_rem) (w - 1) (V2 - L2 - 1):=by
  by_cases c0:2≤ h
  · exact _bp (_bb (h:=h - 1) (by clear * - c0;omega) a8
      (by clear * - a5;omega) (by clear * - as;omega) (by clear * - b;omega)
      (by clear * - ag as b;omega) ah
      (fun y hy=>by rcases mem_cons.mp hy with rfl|hy;clear * - c;omega;exact a3 y hy)
      (by clear * - j l as;omega)
      (by simp only [sum_cons];clear * - i s c a6 b;omega) a1)
  · have a0:h=1:=by clear * - bk c0;omega
    by_cases ay:3≤ p1
    · have an:1 ∈ br∨1 ∈ (V1 - L1)::ₘc_rem:=by
       rcases b7 with h2|c1|c2|cb
       · exfalso;clear * - c0 h2;omega
       · left;rw [← count_pos]
         have bw:B1.count 1=B.count 1 - u:=by
          simp only [B1,count_sub,count_erase_of_ne (by clear * - c4;omega:(1:ℕ)≠ q),
           count_erase_of_ne (by clear * - c3;omega:(1:ℕ)≠ p),count_replicate_self]
         have bx:br.count 1=B1.count 1:=count_erase_of_ne (by clear * - as;omega:(1:ℕ)≠ w) _
         clear * - bw bx c1;omega
       · right;simp [c2]
       · right;exact mem_cons_of_mem cb
      have c8:=_aK (d1 - 1) (w:=w - 1) (v:=V2 - L2 - 1)
       (b_rem:=br) (c_rem:=(V1 - L1)::ₘc_rem)
       (by simp only [card_cons] at a1 ⊢;clear * - a1 a0 ay;omega)
       (by clear * - as;omega) (by clear * - b;omega) (by clear * - ag as b;omega)
       ah
       (fun y hy=>by rcases mem_cons.mp hy with rfl|hy;clear * - c;omega;exact a3 y hy)
       (by clear * - j l as;omega)
       (by simp only [sum_cons];clear * - i s c a6 b;omega)
       (by simp only [card_cons] at a1 ⊢;clear * - a1 a0 a5;omega) an
      have ao:((w - 1)::ₘbr).card+((V2 - L2 - 1)::ₘ(V1 - L1)::ₘc_rem).card - 1=p1:=by clear * - a1 a0;omega
      have c9:=_bG c8
      rwa [ao] at c9
    · have a9:p1=2:=by clear * - a8 ay;omega
      have bi:br=0:=card_eq_zero.mp (by simp only [card_cons] at a1;clear * - a1 a0 a9;omega)
      have ap:c_rem=0:=card_eq_zero.mp (by simp only [card_cons] at a1;clear * - a1 a0 a9;omega)
      have bj:w - 1=d1 - 1:=by
       have:br.sum=0:=by rw [bi];simp
       clear * - this j l as;omega
      have ba:(V1 - L1)+(V2 - L2 - 1)=d1 - 1:=by
       have:c_rem.sum=0:=by rw [ap];simp
       clear * - this i s c a6 b;omega
      have ca:=_cV (d:=d1 - 1) (k₁:=V1 - L1) (k₂:=V2 - L2 - 1)
       (by clear * - c;omega) (by clear * - b;omega) ba
      rw [a9,bi,ap,bj]
      have aq:({V1 - L1,V2 - L2 - 1}:Multiset ℕ)=(V2 - L2 - 1)::ₘ(V1 - L1)::ₘ0 :=
       pair_comm (V1 - L1) (V2 - L2 - 1)
      rwa [aq] at ca
 have bz:=_cC a8 a5 as b b9
 have ar:d1+d2=d:=by clear * - j l;omega
 exact _cJ bc bl bm bp aa bf a5 ai c a6 ar
  a7 n e o g bz bt
private lemma _ch {d h:ℕ} {a b c:Multiset ℕ}
   (an:1≤ h) (ha:Branch d a) (hb:Branch d b) (hc:Branch d c)
   (hrh:a.card+b.card+c.card+2*h=d+2)
   (as:(a.filter (3≤ ·)).card=1)
   (ai:∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={b,c}∧∃ f ∈ a,3≤ f∧∃ p q u k r,2≤ p∧2≤ q∧u≤ B.count 1∧1≤ k∧∃ M D E F:Multiset ℕ, let cf:=M - (E+F);let dc:=D - (E+F);let rs:=E.sum - E.card+(F.sum - F.card); E+F≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x)∧M.card+u=k∧M.sum=p+q+u∧2*k+r=M.sum∧rs+dc.card≤ r∧r - rs≤ cf.sum - 2*cf.card∧(cf.filter Odd).card+2*(dc.filter Even).card≤ r - rs+E.card+F.card∧cf.card+E.sum+E.card≤ p∧cf.card+F.sum+F.card≤ q∧((D=0∧k=a.count 2∧r≤ a.count 1∧∃ W ∈ B,q ∈ B.erase W∧p< W∧∃ V ∈ C,∃ v< V,2≤ v∧3≤ W - p+(V - v)∧v ∈ cf∧v ∈ M∧M - {v}≤ C.erase V)∨(p ∈ B∧q ∈ B.erase p∧∃ m:Bool,let p1:=if m then f - 2 else f - 1; (m→4≤ f)∧k=(if m then a.count 2 else a.count 2 - 1)∧(if m then 1 else 2)≤ r∧p1+1≤ d - M.sum∧r+(d - M.sum - p1)=(if m then a.count 1+2 else a.count 1+3)∧∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1< V1,∃ L2< V2,(if m then 1 else 2)≤ L1∧2≤ L2∧2≤ V2 - L2∧D=(if m then {L2} else {L1,L2})∧{L1,L2}≤ M∧M - {L1,L2}≤(C.erase V1).erase V2∧(∃ w ∈ (B.erase p).erase q,2≤ w∧5≤ w+(V2 - L2))∧(2≤ h∨u< B.count 1∨V1 - L1=1∨1 ∈ (C.erase V1).erase V2 - (M - {L1,L2}))))) :
   ∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x*y*z=1∧Transitive x y z:=by
 rcases ai with ⟨B,C,i,f,aa,ak,p,q,u,k,r,ao,ap,a8,aq, M,D,E,F,ar,t,j,a6,l,a0,ac, a1,a2,n,a3,a4,ab⟩
 have e:Branch d B∧Branch d C:=by
   rcases _b2 i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact ⟨hb,hc⟩
   · exact ⟨hc,hb⟩
 have s:a.card+B.card+C.card+2*h=d+2:=by rcases _b2 i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
 have aj:(∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=B∧fullCycleType z=C∧x*y*z=1∧Transitive x y z) →
     ∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x*y*z=1∧Transitive x y z:=by
   intro hr;rcases _b2 i with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · exact hr
   · exact _aA hr
 apply aj;rcases _cY ha as aa ak with ⟨a9,o,ad⟩
 rcases ab with ⟨au,a5,ae,W,av,al,a7,V,aw,v,af,ax,ag, ah,am,g⟩ |
   ⟨hpB,hqBp,m,hm4,a5,hr_lo,hp1_le,hr_sum_eq,V1,hV1C,V2,hV2C,L1,hL1_lt,L2,hL2_lt, hL1_lo,hL2_2,hVL2_2,hD_eq,hL12_le,g,⟨w,hwB,hw2,hwVL2_5⟩,hguard⟩
 · exact _cb an e.1.1 e.1.2.1 e.2.1 e.2.2.1 s
     a9 o ad ak ao ap a8 aq ar t j l a0 ac
     a1 a2 n a3 a4 au a5 ae av al a7 aw af ax ag
     ah am g
 · exact _ct an e.1.1 e.1.2.1 e.2.1 e.2.2.1 s
     a9 o ad ak ao ap a8 aq ar t j a6 l a0 ac
     a1 a2 n a3 a4 hpB hqBp hm4 a5 hr_lo hp1_le hr_sum_eq
     hV1C hV2C hL1_lt hL2_lt hL1_lo hL2_2 hVL2_2 hD_eq hL12_le g hwB hw2 hwVL2_5 hguard

def H1 : Prop :=
 ∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
   Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
   3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
   ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
   ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
   (a.filter (3≤ ·)).card=0 →
   ¬ (∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={b,c}∧(B.filter (2≤ ·)).card=3 ∧
     ∃ W1 ∈ B,∃ p ∈ B.erase W1,∃ q ∈ (B.erase W1).erase p,3≤ W1∧2≤ p∧2≤ q ∧
     ∃ u1≤ B.count 1,∃ k2,1≤ k2 ∧ ∃ M D ep eq:Multiset ℕ,
     let u2:=B.count 1 - u1;let cf:=M - (ep+eq);let dc:=D - (ep+eq);
     let rs:=ep.sum - ep.card+(eq.sum - eq.card);
     ∃ p0 r2,ep+eq≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
     M.card+u2=k2∧M.sum=p0+q+u2∧2 * k2+r2=M.sum ∧
     rs+dc.card≤ r2∧r2 - rs≤ cf.sum - 2 * cf.card ∧
     (cf.filter Odd).card+2 * (dc.filter Even).card≤ r2 - rs+ep.card+eq.card ∧
     cf.card+ep.sum+ep.card≤ p0∧cf.card+eq.sum+eq.card≤ q ∧
     ((D=0∧3≤ p∧p0=p - 1∧k2 < a.count 2∧r2≤ a.count 1 ∧
       ∃ V ∈ C,∃ v2 < V,2≤ v2∧3≤ V - v2∧v2 ∈ cf∧v2 ∈ M∧M - {v2}≤ C.erase V) ∨
      (p0=p∧k2+2≤ a.count 2∧2≤ r2∧r2≤ a.count 1+2 ∧
       4≤ W1∧W1+u1=2 * (a.count 2 - 2 - k2)+(a.count 1+4 - r2) ∧
       ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1 < V1,∃ L2 < V2,
       2≤ L1∧2≤ L2∧2≤ V1 - L1∧2≤ V2 - L2∧D={L1,L2}∧D≤ M ∧
       M - D≤ (C.erase V1).erase V2 ∧
       (2≤ h∨r2 < a.count 1+2∨V1 - L1=2∨V2 - L2=2∨1 ∈ (C.erase V1).erase V2 - (M - D))))) →
   ∃ x y z:Equiv.Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z


def H2 : Prop :=
 ∀ d h,1≤ h→ 9≤ d→ 7+2 * h≤ d→ ∀ a b c:Multiset ℕ,
   Branch d a→ Branch d b→ Branch d c→ a.card+b.card+c.card+2 * h=d+2 →
   3≤ (a.filter (2≤ ·)).card→ 3≤ (b.filter (2≤ ·)).card→ 3≤ (c.filter (2≤ ·)).card →
   ((1 ∈ a∧1 ∈ b)∨(1 ∈ a∧1 ∈ c)∨(1 ∈ b∧1 ∈ c)) →
   ((1 - 1 / (a.lcm : ℚ))+(1 - 1 / (b.lcm : ℚ))+(1 - 1 / (c.lcm : ℚ))≠ 2) →
   (a.filter (3≤ ·)).card=1 →
   ¬ (∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={b,c} ∧ ∃ f ∈ a,3≤ f ∧
     ∃ p q u k r,2≤ p∧2≤ q∧u≤ B.count 1∧1≤ k ∧ ∃ M D E F:Multiset ℕ,
     let cf:=M - (E+F);let dc:=D - (E+F);let rs:=E.sum - E.card+(F.sum - F.card);
     E+F≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
     M.card+u=k∧M.sum=p+q+u∧2 * k+r=M.sum ∧
     rs+dc.card≤ r∧r - rs≤ cf.sum - 2 * cf.card ∧
     (cf.filter Odd).card+2 * (dc.filter Even).card≤ r - rs+E.card+F.card ∧
     cf.card+E.sum+E.card≤ p∧cf.card+F.sum+F.card≤ q ∧
     ((D=0∧k=a.count 2∧r≤ a.count 1 ∧ ∃ W ∈ B,q ∈ B.erase W∧p < W ∧
       ∃ V ∈ C,∃ v < V,2≤ v∧3≤ W - p+(V - v)∧v ∈ cf∧v ∈ M∧M - {v}≤ C.erase V) ∨
      (p ∈ B∧q ∈ B.erase p ∧ ∃ m:Bool,let p1:=if m then f - 2 else f - 1;
       (m→ 4≤ f)∧k=(if m then a.count 2 else a.count 2 - 1) ∧
       (if m then 1 else 2)≤ r∧p1+1≤ d - M.sum ∧
       r+(d - M.sum - p1)=(if m then a.count 1+2 else a.count 1+3) ∧
       ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1 < V1,∃ L2 < V2,(if m then 1 else 2)≤ L1∧2≤ L2 ∧
       2≤ V2 - L2∧D=(if m then {L2} else {L1,L2})∧{L1,L2}≤ M∧M - {L1,L2}≤ (C.erase V1).erase V2 ∧
       (∃ w ∈ (B.erase p).erase q,2≤ w∧5≤ w+(V2 - L2)) ∧
       (2≤ h∨u < B.count 1∨V1 - L1=1∨1 ∈ (C.erase V1).erase V2 - (M - {L1,L2}))))) →
   ∃ x y z:Equiv.Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
     x * y * z=1∧Transitive x y z


theorem main :
   H1→ H2 →
   OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1.H1:=by
 intro hh1_hyp hh2_hyp d h hh1 hd9 hdeg a b c ha hb hc _ _ _ hrh _
   hra3 hrb3 hrc3 hboth1 _ _ _ hlcm hr3 _
 have hdisp : ∀ X Y Z:Multiset ℕ,({X,Y,Z}:Multiset (Multiset ℕ))={a,b,c} →
     ((1 ∈ X∧1 ∈ Y)∨(1 ∈ X∧1 ∈ Z)∨(1 ∈ Y∧1 ∈ Z)) →
     ((1 - 1 / (X.lcm : ℚ))+(1 - 1 / (Y.lcm : ℚ))+(1 - 1 / (Z.lcm : ℚ))≠ 2) →
     (X.filter (3≤ ·)).card≤ 1 →
     ∃ x y z:Perm (Fin d),fullCycleType x=a∧fullCycleType y=b∧fullCycleType z=c ∧
       x * y * z=1∧Transitive x y z:=by
   intro X Y Z htr hbothX hlcmX hX3;rcases _c8 htr ha hb hc with ⟨hX,hY,hZ⟩
   rcases _c8 (P:=fun m => 3≤ (m.filter (2≤ ·)).card) htr hra3 hrb3 hrc3 with ⟨hXr,hYr,hZr⟩
   have hrhX:X.card+Y.card+Z.card+2 * h=d+2:=by
     rw [_cr htr];exact hrh
   refine _bE htr ?_
   by_cases h0:(X.filter (3≤ ·)).card=0
   · by_cases hcov : ∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={Y,Z} ∧
         (B.filter (2≤ ·)).card=3 ∧
         ∃ W1 ∈ B,∃ p ∈ B.erase W1,∃ q ∈ (B.erase W1).erase p,3≤ W1∧2≤ p∧2≤ q ∧
         ∃ u1≤ B.count 1,∃ k2,1≤ k2 ∧ ∃ M D ep eq:Multiset ℕ,
         let u2:=B.count 1 - u1;let cf:=M - (ep+eq);let dc:=D - (ep+eq);
         let rs:=ep.sum - ep.card+(eq.sum - eq.card);
         ∃ p0 r2,ep+eq≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
         M.card+u2=k2∧M.sum=p0+q+u2∧2 * k2+r2=M.sum ∧
         rs+dc.card≤ r2∧r2 - rs≤ cf.sum - 2 * cf.card ∧
         (cf.filter Odd).card+2 * (dc.filter Even).card≤ r2 - rs+ep.card+eq.card ∧
         cf.card+ep.sum+ep.card≤ p0∧cf.card+eq.sum+eq.card≤ q ∧
         ((D=0∧3≤ p∧p0=p - 1∧k2 < X.count 2∧r2≤ X.count 1 ∧
           ∃ V ∈ C,∃ v2 < V,2≤ v2∧3≤ V - v2∧v2 ∈ cf∧v2 ∈ M∧M - {v2}≤ C.erase V) ∨
          (p0=p∧k2+2≤ X.count 2∧2≤ r2∧r2≤ X.count 1+2 ∧
           4≤ W1∧W1+u1=2 * (X.count 2 - 2 - k2)+(X.count 1+4 - r2) ∧
           ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1 < V1,∃ L2 < V2,
           2≤ L1∧2≤ L2∧2≤ V1 - L1∧2≤ V2 - L2∧D={L1,L2}∧D≤ M ∧
           M - D≤ (C.erase V1).erase V2 ∧
           (2≤ h∨r2 < X.count 1+2∨V1 - L1=2∨V2 - L2=2∨1 ∈ (C.erase V1).erase V2 - (M - D))))
     · exact _cg hh1 hX hY hZ hrhX h0 hcov
     · exact hh1_hyp d h hh1 hd9 hdeg X Y Z hX hY hZ hrhX hXr hYr hZr hbothX hlcmX h0 hcov
   · have h1:(X.filter (3≤ ·)).card=1:=by omega
     by_cases hcov : ∃ B C:Multiset ℕ,({B,C}:Multiset (Multiset ℕ))={Y,Z} ∧ ∃ f ∈ X,3≤ f ∧
         ∃ p q u k r,2≤ p∧2≤ q∧u≤ B.count 1∧1≤ k ∧ ∃ M D E F:Multiset ℕ,
         let cf:=M - (E+F);let dc:=D - (E+F);let rs:=E.sum - E.card+(F.sum - F.card);
         E+F≤ M∧1≤ cf.card∧(∀ x ∈ cf,2≤ x)∧(∀ x ∈ dc,3≤ x) ∧
         M.card+u=k∧M.sum=p+q+u∧2 * k+r=M.sum ∧
         rs+dc.card≤ r∧r - rs≤ cf.sum - 2 * cf.card ∧
         (cf.filter Odd).card+2 * (dc.filter Even).card≤ r - rs+E.card+F.card ∧
         cf.card+E.sum+E.card≤ p∧cf.card+F.sum+F.card≤ q ∧
         ((D=0∧k=X.count 2∧r≤ X.count 1 ∧ ∃ W ∈ B,q ∈ B.erase W∧p < W ∧
           ∃ V ∈ C,∃ v < V,2≤ v∧3≤ W - p+(V - v)∧v ∈ cf∧v ∈ M∧M - {v}≤ C.erase V) ∨
          (p ∈ B∧q ∈ B.erase p ∧ ∃ m:Bool,let p1:=if m then f - 2 else f - 1;
           (m→ 4≤ f)∧k=(if m then X.count 2 else X.count 2 - 1) ∧
           (if m then 1 else 2)≤ r∧p1+1≤ d - M.sum ∧
           r+(d - M.sum - p1)=(if m then X.count 1+2 else X.count 1+3) ∧
           ∃ V1 ∈ C,∃ V2 ∈ C.erase V1,∃ L1 < V1,∃ L2 < V2,(if m then 1 else 2)≤ L1∧2≤ L2 ∧
           2≤ V2 - L2∧D=(if m then {L2} else {L1,L2})∧{L1,L2}≤ M∧M - {L1,L2}≤ (C.erase V1).erase V2 ∧
           (∃ w ∈ (B.erase p).erase q,2≤ w∧5≤ w+(V2 - L2)) ∧
           (2≤ h∨u < B.count 1∨V1 - L1=1∨1 ∈ (C.erase V1).erase V2 - (M - {L1,L2}))))
     · exact _ch hh1 hX hY hZ hrhX h1 hcov
     · exact hh2_hyp d h hh1 hd9 hdeg X Y Z hX hY hZ hrhX hXr hYr hZr hbothX hlcmX h1 hcov
 rcases hr3 with ha3 | hb3 | hc3
 · exact hdisp a b c rfl hboth1 hlcm ha3
 · exact hdisp b a c (by simp only [insert_eq_cons,← singleton_add];ac_rfl)
     (by tauto) (by intro hq;apply hlcm;linarith) hb3
 · exact hdisp c a b (by simp only [insert_eq_cons,← singleton_add];ac_rfl)
     (by tauto) (by intro hq;apply hlcm;linarith) hc3

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H2_R1_H1_R1
