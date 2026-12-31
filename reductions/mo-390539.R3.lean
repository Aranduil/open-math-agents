import OMAStatements.S_mo_390539

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/390539
-- SPDX-License-Identifier: Apache-2.0

/-!
# Counting at a negative level in the modular coloring problem

For every uniformity k > 2, coordinatewise periodicity of the labels modulo
choose(2*k-1,k) is impossible for any period. We run the recurrence for
weighted counts backwards from the empty prefix. All constant words give
positive contributions there. A finite difference bound gives zero instead.

For triples we also obtain a much more local test. For every q > 1 coprime
to 6, consider the residue of the label of
(0, 1, q+1). On triples meeting {1, q+1}, even membership in this single
residue class cannot be a function of the three vertex residues modulo q.
The proof uses quadratic extrapolation of star counts.
-/

namespace OMA.R_mo_390539_R3
open OMA.S_mo_390539 Finset

/- We read a set in decreasing order. Index n stands for a prefix of
length n-k, so the empty prefix has index k. -/
private theorem counter_exists (k P : ℕ) :
    ∃ T : ℕ → (List ℕ → ℤ) → ℕ → ℤ,
      (∀ w n, T 0 w n = w []) ∧
      (∀ d w, T (d+1) w k = 0) ∧
      ∀ d w n, T (d+1) w (n+1) - T (d+1) w n =
        T d (fun l => w ((n%P)::l)) n := by
  let T : ℕ → (List ℕ → ℤ) → ℕ → ℤ := Nat.rec
    (motive := fun _ => (List ℕ → ℤ) → ℕ → ℤ) (fun w _ => w [])
    (fun _ A w n => (∑ i ∈ range n, A (fun l => w ((i%P)::l)) i) -
                    (∑ i ∈ range k, A (fun l => w ((i%P)::l)) i))
  refine ⟨T,fun _ _ => rfl,?_,?_⟩
  · intro d w
    exact sub_self _
  · intro d w n
    let F := fun i => T d (fun l => w ((i%P)::l)) i
    change ((∑ i ∈ range (n+1), F i) - ∑ i ∈ range k, F i) -
      ((∑ i ∈ range n, F i) - ∑ i ∈ range k, F i) = F n
    rw [sum_range_succ]
    ring

section
variable {k P : ℕ} {T : ℕ → (List ℕ → ℤ) → ℕ → ℤ}
  (h0 : ∀ w n, T 0 w n = w [])
  (hk : ∀ d w, T (d+1) w k = 0)
  (hs : ∀ d w n, T (d+1) w (n+1) - T (d+1) w n =
        T d (fun l => w ((n%P)::l)) n)

include h0 hk hs in
private theorem positive_count (d : ℕ) (w : List ℕ → ℤ) (n : ℕ) :
    T d w (k+n) = ∑ t ∈ powersetCard d (range n),
      w ((t.sort (· ≥ ·)).map fun i => (k+i)%P) := by
  induction d generalizing w n with
  | zero => simp [h0]
  | succ d ih =>
    induction n with
    | zero => rw [Nat.add_zero k,hk, powersetCard_eq_empty.mpr (by simp),sum_empty]
    | succ n hn =>
      let A := powersetCard (d+1) (range n)
      let B := powersetCard d (range n)
      have old {m : ℕ} {t : Finset ℕ} (ht : t ∈ powersetCard m (range n)) :
          ∀ x ∈ t, x < n := fun _ hx => mem_range.mp ((mem_powersetCard.mp ht).1 hx)
      have miss {m : ℕ} {t : Finset ℕ} (ht : t ∈ powersetCard m (range n)) :
          n ∉ t := fun hn' => (lt_irrefl n) (old ht n hn')
      have dis : Disjoint A (B.image (insert n)) := by
        apply disjoint_left.mpr
        intro t ht h
        obtain ⟨e,_,rfl⟩ := mem_image.mp h
        exact miss ht (mem_insert_self _ _)
      have inj : Set.InjOn (fun t : Finset ℕ => insert n t) (B : Set (Finset ℕ)) := by
        intro b hb c hc he
        have e := congrArg (fun s : Finset ℕ => s.erase n) he
        simpa [miss hb,miss hc] using e
      rw [range_add_one, powersetCard_succ_insert (notMem_range_self),sum_union dis,
        sum_image inj, ← hn, ← Nat.add_assoc k n 1, ← sub_eq_iff_eq_add', hs, ih]
      refine sum_congr rfl fun t ht => ?_
      rw [sort_insert (· ≥ ·) (fun x hx => (old ht x hx).le) (miss ht)]
      rfl

include h0 hk hs in
private theorem negative_bound (d : ℕ) (w : List ℕ → ℤ) (b : ℤ)
    (hw : ∀ l, l.length = d → b ≤ w l) (t : ℕ) (ht : t ≤ k) :
    b * (t.multichoose d : ℤ) +
      (if d = 0 then w [] - b else
        ∑ i ∈ range t, (w (List.replicate d ((k-(i+1))%P)) - b)) ≤
      (-1:ℤ)^d * T d w (k-t) := by
  induction d generalizing w t with
  | zero => simp [h0]
  | succ d ih =>
    induction t with
    | zero => simp [hk]
    | succ t it =>
      have small (l : List ℕ) (hl : l.length = d) :
          b ≤ w (((k-(t+1))%P)::l) := hw _ (by simp [hl])
      have recu := ih _ small (t+1) ht
      have high : w (List.replicate (d+1) ((k-(t+1))%P)) - b ≤
          (if d = 0 then w [((k-(t+1))%P)] - b else
            ∑ i ∈ range (t+1), (w (((k-(t+1))%P)::List.replicate d ((k-(i+1))%P))-b)) := by
        rw [List.replicate_succ]
        split
        · subst d; simp
        · apply single_le_sum (f := fun i => w (((k-(t+1))%P)::List.replicate d ((k-(i+1))%P))-b) (s := range (t+1)) (a := t)
          · intro i _
            exact sub_nonneg.mpr (small _ (by simp))
          · exact mem_range.mpr (by omega)
      have hstep := hs d w (k-(t+1))
      rw [show k-(t+1)+1 = k-t by omega] at hstep
      have prev := it (by omega)
      simp only [Nat.succ_ne_zero, if_false] at prev ⊢
      rw [Nat.multichoose_succ_succ,Int.natCast_add,sum_range_succ]
      have hmul := congrArg (fun x : ℤ => (-1:ℤ)^d * x) hstep
      rw [pow_succ] at prev ⊢
      linarith only [prev,high,recu,hmul]


include h0 hs in
private theorem extrapolate_all (d : ℕ) (w : List ℕ → ℤ)
    (hz : ∀ m : ℕ, 1 ≤ m → m ≤ d+1 → T d w (m*P) = 0) : T d w 0 = 0 := by
  let D : (ℕ → ℤ) → (ℕ → ℤ) := fun F m => F (m+1) - F m
  have lin (e : ℕ) (A : ℕ → ℕ → ℤ) :
      D^[e] (fun m => ∑ i ∈ range P, A i m) =
        fun m => ∑ i ∈ range P, D^[e] (A i) m := by
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [Function.iterate_succ_apply',ih]
      funext m
      simp only [Function.iterate_succ_apply',D,sum_sub_distrib]
  have vanish (e : ℕ) (g : List ℕ → ℤ) (r : ℕ) :
      D^[e+1] (fun m => T e g (m*P+r)) = 0 := by
    induction e generalizing g r with
    | zero => funext m; simp [D,h0]
    | succ e ih =>
      let A := fun i m : ℕ => T e (fun l => g (((r+i)%P)::l)) (m*P+(r+i))
      have step : D (fun m => T (e+1) g (m*P+r)) =
          fun m => ∑ i ∈ range P, A i m := by
        funext m
        dsimp only [D]
        have tel := sum_range_sub (fun i => T (e+1) g (m*P+r+i)) P
        simp only [Nat.add_zero] at tel
        rw [show (m+1)*P+r = m*P+r+P by ring, ← tel]
        refine sum_congr rfl fun i _ => ?_
        dsimp only [A]
        rw [← Nat.add_assoc (m*P+r),hs, Nat.add_assoc (m*P),Nat.mul_comm m P,Nat.mul_add_mod]
      rw [Function.iterate_succ_apply,step,lin]
      funext m
      refine sum_eq_zero (fun i _ => ?_)
      dsimp only [A]
      rw [ih]
      rfl
  have backward (e : ℕ) (F : ℕ → ℤ) (he : D^[e+1] F = 0)
      (hh : ∀ m : ℕ, 1 ≤ m → m ≤ e+1 → F m = 0) : F 0 = 0 := by
    induction e generalizing F with
    | zero =>
      have h : F 1 - F 0 = 0 := congrFun he 0
      rw [hh 1 (by omega) (by omega)] at h
      omega
    | succ e ih =>
      rw [Function.iterate_succ_apply] at he
      have h : F 1 - F 0 = 0 := ih (D F) he (fun m hm hm' => by
        dsimp [D]; rw [hh _ (by omega) (by omega),hh _ (by omega) (by omega),sub_zero])
      rw [hh 1 (by omega) (by omega)] at h
      omega
  simpa using backward d _ (vanish d w 0) hz

end

private theorem palette_all {k n : ℕ} (hk : 2 < k) (hn : k ≤ n) :
    M k n = (n-1).choose (k-1) := by
  have u := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)] at u
  unfold M
  apply Nat.div_eq_of_eq_mul_right (by omega)
  exact (mul_comm _ _).trans u.symm

private theorem mirror {k n : ℕ} (hk : 2 < k) (hn : k ≤ n)
    (hd : (k-1).factorial * (k.multichoose k) ∣ n+k) :
    k.multichoose k ∣ M k n := by
  let D := (k-1).factorial * k.multichoose k
  have e : (2*k-1).descFactorial (k-1) = D := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    dsimp [D]
    rw [Nat.multichoose_eq, ← two_mul]
    congr 1
    have u := Nat.choose_symm (n := 2*k-1) (k := k) (by omega)
    rwa [show 2*k-1-k = k-1 by omega] at u
  have pos : (∏ i ∈ range (k-1), (↑(k+1+i) : ℤ)) = ↑D := by
    rw [← e,Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    rw [← prod_range_reflect (fun i => (↑(k+1+i) : ℤ))]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    congr 1
    omega
  have cong : (∏ i ∈ range (k-1), (↑(n-1-i) : ℤ)) ≡
      ∏ i ∈ range (k-1), -(↑(k+1+i) : ℤ) [ZMOD (D : ℤ)] := by
    apply Int.ModEq.prod
    intro i hi
    have := mem_range.mp hi
    rw [Int.modEq_iff_dvd, show -(↑(k+1+i) : ℤ) - ↑(n-1-i) = -(↑(n+k) : ℤ) by omega]
    exact dvd_neg.mpr (by exact_mod_cast hd)
  have l : (D : ℤ) ∣ ∏ i ∈ range (k-1), (↑(n-1-i) : ℤ) := by
    apply cong.dvd_iff.mpr
    rw [show (fun i : ℕ => -(↑(k+1+i) : ℤ)) = (fun i => (-1:ℤ) * ↑(k+1+i)) by funext; simp]
    rw [prod_mul_distrib,pos]
    exact dvd_mul_left _ _
  rw [← Nat.cast_prod] at l
  have h : D ∣ ∏ i ∈ range (k-1), (n-1-i) := by exact_mod_cast l
  rw [← Nat.descFactorial_eq_prod_range,Nat.descFactorial_eq_factorial_mul_choose] at h
  rw [palette_all hk hn]
  exact Nat.dvd_of_mul_dvd_mul_left (Nat.factorial_pos _) h
private theorem cycles (q r : ℕ) (_hq : 1 < q) (hr : r < q)
    (n : ℕ) (hd : q ∣ n) :
    (∑ i ∈ range n, ((if i % q = r then (q : ℤ) else 0) - 1)) = 0 := by
  obtain ⟨m,rfl⟩ := hd
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
    have u : (∑ i ∈ range q, if (q*m+i) % q = r then (q : ℤ) else 0) =
        ∑ i ∈ range q, if i = r then (q : ℤ) else 0 := by
      refine sum_congr rfl ?_
      intro i hi
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp hi)]
    rw [u, sum_ite_eq', if_pos (mem_range.mpr hr), sub_self]

private theorem full_star {k n q : ℕ} (f : (Fin k → ℕ) → ℤ)
    (hk : 2 < k) (hn : k ≤ n) (hc : IsColoring k n f) (hq : 1 < q)
    (hd : q ∣ M k n) (r v : ℕ) (hr : r < q) (hv : v < n)
    (A : Finset ℕ → Fin k → ℕ)
    (ha : ∀ t, #t = k → StrictMono (A t) ∧ Set.range (A t) = ↑t) :
    (∑ t ∈ (powersetCard k (range n)).filter (v ∈ ·),
      ((if (f (A t) % (q : ℤ)).toNat = r then (q:ℤ) else 0)-1)) = 0 := by
  let E := (powersetCard k (range n)).filter (v ∈ ·)
  have size : #E = M k n := by
    rw [palette_all hk hn]
    have c : #((range n).erase v) = n-1 := by
      rw [card_erase_of_mem (mem_range.mpr hv), card_range]
    have e : E = (powersetCard (k-1) ((range n).erase v)).image (insert v) := by
      ext t
      constructor
      · intro ht
        obtain ⟨he,hv'⟩ := mem_filter.mp ht
        obtain ⟨lt,et⟩ := mem_powersetCard.mp he
        exact mem_image.mpr ⟨t.erase v,mem_powersetCard.mpr ⟨erase_subset_erase _ lt,
          by rw [card_erase_of_mem hv',et]⟩,insert_erase hv'⟩
      · intro ht
        obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
        obtain ⟨le,es⟩ := mem_powersetCard.mp hs
        have ms : v ∉ s := fun h => notMem_erase _ _ (le h)
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨insert_subset (mem_range.mpr hv) (le.trans (erase_subset _ _)),
          by rw [card_insert_of_notMem ms, es]; omega⟩,mem_insert_self _ _⟩
    rw [e,card_image_of_injOn,card_powersetCard,c]
    intro s hs t ht he
    have ms : v ∉ s := fun h => notMem_erase _ _ ((mem_powersetCard.mp hs).1 h)
    have mt : v ∉ t := fun h => notMem_erase _ _ ((mem_powersetCard.mp ht).1 h)
    have e' := congrArg (fun u : Finset ℕ => u.erase v) he
    simpa [ms,mt] using e'
  have hm : 0 < M k n := by rw [palette_all hk hn]; exact Nat.choose_pos (by omega)
  let R := fun t => (f (A t) % (M k n : ℤ)).toNat
  have castR (t) : (R t : ℤ) = f (A t) % (M k n : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have spec (t : Finset ℕ) (ht : t ∈ E) : StrictMono (A t) ∧ Set.range (A t) = ↑t ∧
      (∀ i, A t i < n) ∧ v ∈ Set.range (A t) := by
    obtain ⟨le,et⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    obtain ⟨m,a⟩ := ha t et
    refine ⟨m,a,?_,by rw [a]; exact (mem_filter.mp ht).2⟩
    intro i
    exact mem_range.mp (le (show A t i ∈ (t : Set ℕ) by rw [← a]; exact ⟨i,rfl⟩))
  have inj : Set.InjOn R ↑E := by
    intro s hs t ht h
    obtain ⟨ms,es,bs,vs⟩ := spec s hs
    obtain ⟨mt,et,bt,vt⟩ := spec t ht
    have e : (R s : ℤ) = (R t : ℤ) := congrArg _ h
    rw [castR,castR] at e
    have a := (hc _ _ ms mt bs bt e).resolve_right (fun d => Set.disjoint_left.mp d vs vt)
    exact Finset.coe_injective (es.symm.trans ((congrArg Set.range a).trans et))
  have full : E.image R = range (M k n) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨t,_,rfl⟩ := mem_image.mp hu
      have h := Int.emod_lt_of_pos (f (A t)) (show 0 < (M k n : ℤ) by omega)
      rw [← castR] at h
      exact mem_range.mpr (by omega)
    · rw [card_image_of_injOn inj,card_range,size]
  have h := cycles q r hq hr _ hd
  rw [← full,sum_image inj] at h
  refine Eq.trans (sum_congr rfl ?_) h
  intro t _
  have u : R t % q = (f (A t) % (q : ℤ)).toNat := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_emod,castR,Int.emod_emod_of_dvd _ (by exact_mod_cast hd),
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  rw [u]

private theorem diagonal_weight (k q : ℕ) (g : List ℕ → ℕ)
    (W : List ℕ → ℤ)
    (hW : ∀ l, W l =
      (l.map fun x => (if g l = g (List.replicate k x) then (q:ℤ) else 0) - 1).sum) :
    (∀ l, l.length = k → -(k:ℤ) ≤ W l) ∧
    (∀ x, W (List.replicate k x) = (k:ℤ)*(q-1)) := by
  constructor
  · intro l hl
    rw [hW]
    generalize g l = r
    rw [← hl]
    have h (m : List ℕ) : -(m.length : ℤ) ≤
        (m.map fun x => (if r = g (List.replicate l.length x) then (q:ℤ) else 0)-1).sum := by
      induction m with
      | nil => simp
      | cons a m ih =>
        simp only [List.length_cons,List.map_cons,List.sum_cons]
        split <;> omega
    exact h _
  · intro x
    rw [hW,List.map_replicate,List.sum_replicate,if_pos rfl,nsmul_eq_mul]

private theorem weight_zero {k q P n : ℕ} (f : (Fin k → ℕ) → ℤ)
    (hk : 2 < k) (hn : k ≤ n) (hc : IsColoring k n f) (hq : 1 < q)
    (hd : q ∣ M k n)
    (g : List ℕ → ℕ) (hg : ∀ l, g l < q)
    (he : ∀ t ∈ powersetCard k (range n), ∀ e : #t = k,
      g ((t.sort (· ≥ ·)).map fun i => (k+i)%P) =
       (f (t.orderEmbOfFin e) % (q:ℤ)).toNat)
    (W : List ℕ → ℤ)
    (hW : ∀ l, W l =
      (l.map fun x => (if g l = g (List.replicate k x) then (q:ℤ) else 0) - 1).sum) :
    (∑ t ∈ powersetCard k (range n), W ((t.sort (· ≥ ·)).map fun i => (k+i)%P)) = 0 := by
  let A : Finset ℕ → Fin k → ℕ := fun t =>
    if h : #t = k then (t.orderEmbOfFin h : Fin k → ℕ) else fun _ => 0
  have ha (t : Finset ℕ) (h : #t = k) : StrictMono (A t) ∧ Set.range (A t) = ↑t := by
    dsimp [A]
    rw [dif_pos h]
    exact ⟨(t.orderEmbOfFin h).strictMono,range_orderEmbOfFin t h⟩
  let E := powersetCard k (range n)
  let score := fun (t : Finset ℕ) (v : ℕ) =>
    (if (f (A t) % (q:ℤ)).toNat = g (List.replicate k ((k+v)%P))
     then (q:ℤ) else 0) - 1
  have h (t) (ht : t ∈ E) : W ((t.sort (· ≥ ·)).map fun i => (k+i)%P) =
      ∑ v ∈ range n, if v ∈ t then score t v else 0 := by
    obtain ⟨le,et⟩ := mem_powersetCard.mp ht
    have e : (range n).filter (· ∈ t) = t := by
      ext v
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨le h,h⟩⟩
    rw [← sum_filter,e,hW,he t ht et,List.map_map]
    have l := List.sum_toFinset (score t) (t.sort_nodup (· ≥ ·))
    rw [sort_toFinset] at l
    rw [l]
    simp only [score,A,dif_pos et,Function.comp_def]
  rw [sum_congr rfl h,sum_comm]
  apply sum_eq_zero
  intro v hv
  rw [← sum_filter]
  exact full_star f hk hn hc hq hd _ v (hg _) (mem_range.mp hv) A ha

private theorem reversed_input (t : Finset ℕ) :
    (t.sort (· ≥ ·)).reverse = t.sort (· ≤ ·) := by
  have e := (List.toFinset_sort (· ≤ ·) (List.nodup_reverse.mpr (t.sort_nodup (· ≥ ·)))).mpr
    (show (t.sort (· ≥ ·)).reverse.Pairwise (· ≤ ·) by
       rw [List.pairwise_reverse]
       exact t.pairwise_sort (· ≥ ·))
  simpa using e.symm

private theorem encode {k q P L : ℕ} (f : (Fin k → ℕ) → ℤ)
    (hq : 1 < q)
    (hp : ∀ a b : Fin k → ℕ, StrictMono a → StrictMono b →
      (∀ i, a i < L) → (∀ i, b i < L) →
      (∀ i, a i % P = b i % P) → f a % (q:ℤ) = f b % (q:ℤ)) :
    ∃ g : List ℕ → ℕ, (∀ l, g l < q) ∧ ∀ t ∈ powersetCard k (range L), ∀ e : #t = k,
      g ((t.sort (· ≥ ·)).map fun i => (k+i)%P) =
       (f (t.orderEmbOfFin e) % (q:ℤ)).toNat := by
  classical
  let u := fun t : Finset ℕ => (t.sort (· ≥ ·)).map fun i => (k+i)%P
  have h (l : List ℕ) : ∃ r : ℕ, r < q ∧ ∀ t ∈ powersetCard k (range L), ∀ e : #t = k,
      u t = l → r = (f (t.orderEmbOfFin e) % (q:ℤ)).toNat := by
    by_cases existsT : ∃ t ∈ powersetCard k (range L), u t = l
    · obtain ⟨s,hs,rfl⟩ := existsT
      obtain ⟨le,es⟩ := mem_powersetCard.mp hs
      refine ⟨(f (s.orderEmbOfFin es) % (q:ℤ)).toNat,?_,?_⟩
      · have := Int.emod_lt_of_pos (f (s.orderEmbOfFin es)) (show 0 < (q:ℤ) by omega)
        omega
      intro t ht et e
      have small (b : Finset ℕ) (sub : b ⊆ range L) (eq : #b = k) (i : Fin k) :
          b.orderEmbOfFin eq i < L := by
        apply mem_range.mp
        apply sub
        change b.orderEmbOfFin eq i ∈ (b : Set ℕ)
        rw [← range_orderEmbOfFin b eq]
        exact ⟨i,rfl⟩
      apply congrArg Int.toNat
      apply hp _ _ (s.orderEmbOfFin es).strictMono (t.orderEmbOfFin et).strictMono
        (small _ le es) (small _ (mem_powersetCard.mp ht).1 et)
      intro i
      have E := congrArg List.reverse e
      simp only [u,← List.map_reverse,reversed_input] at E
      have eq := List.getElem_of_eq E (i := i.val) (by simp [et])
      rw [List.getElem_map,List.getElem_map] at eq
      rw [orderEmbOfFin_apply,orderEmbOfFin_apply]
      apply Nat.ModEq.add_left_cancel' k
      exact eq.symm
    · exact ⟨0,by omega,fun t ht _ he => (existsT ⟨t,ht,he⟩).elim⟩
  choose g hg using h
  exact ⟨g,fun l => (hg l).1,fun t ht e => (hg (u t)).2 t ht e rfl⟩

theorem no_period {k : ℕ} (hk : 2 < k) (f : (Fin k → ℕ) → ℤ)
    (hf : ∀ n : ℕ, 0 < n → k ∣ n → IsColoring k n f)
    (P : ℕ) (hP : 2*k ≤ P) (hp : k ∣ P)
    (hm : (k-1).factorial * k.multichoose k ∣ P) :
    ∃ a b : Fin k → ℕ, StrictMono a ∧ StrictMono b ∧
      (∀ i, a i < (k+1)*P) ∧ (∀ i, b i < (k+1)*P) ∧
      (∀ i, a i % P = b i % P) ∧
      f a % (k.multichoose k:ℤ) ≠ f b % (k.multichoose k:ℤ) := by
  classical
  let q := k.multichoose k
  have hq : 1 < q := by
    dsimp [q]
    rw [Nat.multichoose_eq]
    have h := Nat.choose_le_choose k (show k+1 ≤ k+k-1 by omega)
    rw [Nat.choose_succ_self_right] at h
    omega
  by_contra bad
  obtain ⟨g,hg,he⟩ := encode (P := P) (L := (k+1)*P) f hq
    (fun a b sa sb ha hb e => by
      by_contra ne
      exact bad ⟨a,b,sa,sb,ha,hb,e,ne⟩)
  let W := fun l : List ℕ =>
      (l.map fun x => (if g l = g (List.replicate k x) then (q:ℤ) else 0) - 1).sum
  obtain ⟨T,h0,hk0,hs⟩ := counter_exists k P
  have vanish : T k W 0 = 0 := by
    apply extrapolate_all h0 hs
    intro m hm1 hm2
    let n := m*P-k
    have lo : P ≤ m*P := Nat.le_mul_of_pos_left _ hm1
    have eq : k+n = m*P := by dsimp [n];omega
    have hn : k ≤ n := by omega
    have hkn : k ∣ n := Nat.dvd_sub (dvd_mul_of_dvd_right hp _) (dvd_refl _)
    have hdn : (k-1).factorial * k.multichoose k ∣ n+k := by
      rw [add_comm,eq]
      exact dvd_mul_of_dvd_right hm _
    rw [← eq, positive_count h0 hk0 hs]
    apply weight_zero f hk hn (hf n (by omega) hkn) hq (mirror hk hn hdn) g hg _ W (fun _ => rfl)
    intro t ht et
    apply he
    refine mem_powersetCard.mpr ⟨(mem_powersetCard.mp ht).1.trans (range_mono ?_),et⟩
    have := Nat.mul_le_mul_right P hm2
    omega
  obtain ⟨low,diag⟩ := diagonal_weight k q g W (fun _ => rfl)
  have lb := negative_bound h0 hk0 hs k W (-(k:ℤ)) low k le_rfl
  rw [if_neg (by omega),Nat.sub_self,vanish,mul_zero] at lb
  simp only [diag,sum_const,card_range,nsmul_eq_mul] at lb
  change -(k:ℤ)*q + (k:ℤ)*((k:ℤ)*(q-1) - -(k:ℤ)) ≤ 0 at lb
  have pos : (0:ℤ) < (k:ℤ) * q * ((k:ℤ)-1) := by
    have : 0 < (k:ℤ)-1 := by omega
    positivity
  linarith only [pos,lb]

private theorem palette (n : ℕ) : M 3 (n+1) = n.choose 2 := by
  unfold M
  apply Nat.div_eq_of_eq_mul_right (by omega)
  exact (mul_comm _ _).trans (Nat.add_one_mul_choose_eq n 2).symm

private theorem star (f : (Fin 3 → ℕ) → ℤ) (n v q r : ℕ) (hn : 2 ≤ n) (hv : v ≤ n)
    (hq : 1 < q) (hr : r < q) (hd : q ∣ M 3 (n+1))
    (hc : IsColoring 3 (n+1) f)
    (w : ℕ → ℕ → ℕ → ℤ)
    (hw : ∀ a b c : ℕ, a < b → b < c → c ≤ n → (a = v ∨ b = v ∨ c = v) →
      w a b c = (if f ![a,b,c] % (q : ℤ) = (r : ℤ) then (q : ℤ) else 0) - 1) :
    (∑ j ∈ range n, ∑ i ∈ range j,
      if j < v then w i j v else if i < v then w i v (j+1)
      else w v (i+1) (j+1)) = 0 := by
  let E : Finset (Σ _ : ℕ, ℕ) := (range n).sigma fun j => range j
  let A : (Σ _ : ℕ, ℕ) → Fin 3 → ℕ := fun p =>
    if p.1 < v then ![p.2,p.1,v] else if p.2 < v then ![p.2,v,p.1+1]
    else ![v,p.2+1,p.1+1]
  have spec (p) (hp : p ∈ E) :
      StrictMono (A p) ∧ (∀ i, A p i < n+1) ∧ v ∈ Set.range (A p) := by
    obtain ⟨j,i⟩ := p
    simp [E] at hp
    dsimp [A]
    split_ifs
    · refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_,?_,2,rfl⟩
      · intro l; fin_cases l <;> simp <;> omega
      · intro l; fin_cases l <;> simp <;> omega
    · refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_,?_,1,rfl⟩
      · intro l; fin_cases l <;> simp <;> omega
      · intro l; fin_cases l <;> simp <;> omega
    · refine ⟨Fin.strictMono_iff_lt_succ.mpr ?_,?_,0,rfl⟩
      · intro l; fin_cases l <;> simp <;> omega
      · intro l; fin_cases l <;> simp <;> omega
  have hm : 0 < M 3 (n+1) := by
    rw [palette]
    exact Nat.choose_pos hn
  let R := fun p => (f (A p) % (M 3 (n+1) : ℤ)).toNat
  have castR (p) : (R p : ℤ) = f (A p) % (M 3 (n+1) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have inj : Set.InjOn R ↑E := by
    intro p hp t ht e
    obtain ⟨sp,bp,vp⟩ := spec p hp
    obtain ⟨st,bt,vt⟩ := spec t ht
    have eq := congrArg Int.ofNat e
    change (R p : ℤ) = (R t : ℤ) at eq
    rw [castR,castR] at eq
    have he := (hc _ _ sp st bp bt eq).resolve_right (fun d => Set.disjoint_left.mp d vp vt)
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    obtain ⟨j,i⟩ := p
    obtain ⟨l,k⟩ := t
    simp [E] at hp ht
    dsimp [A] at e0 e1 e2
    split_ifs at e0 e1 e2 <;> simp at e0 e1 e2 <;> congr 1 <;> omega
  have full : E.image R = range (M 3 (n+1)) := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨p,_,rfl⟩ := mem_image.mp hu
      have h := Int.emod_lt_of_pos (f (A p)) (show 0 < (M 3 (n+1) : ℤ) by omega)
      rw [← castR] at h
      exact mem_range.mpr (by omega)
    · rw [card_image_of_injOn inj,card_range]
      simp only [E,card_sigma,card_range,sum_range_id,palette,Nat.choose_two_right,le_refl]
  have h := cycles q r hq hr _ hd
  rw [← full, sum_image inj, sum_sigma] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  have hmod : (R ⟨j,i⟩ % q = r) ↔ f (A ⟨j,i⟩) % (q : ℤ) = (r : ℤ) := by
    rw [← Int.natCast_inj, Int.natCast_emod, castR, Int.emod_emod_of_dvd _ (by exact_mod_cast hd)]
  rw [if_congr hmod rfl rfl]
  have hjn := mem_range.mp hj
  have hij := mem_range.mp hi
  dsimp [A]
  by_cases a : j < v
  · simp only [if_pos a]; exact hw _ _ _ hij a hv (by simp)
  simp only [if_neg a]
  by_cases b : i < v
  · simp only [if_pos b]; exact hw _ _ _ b (by omega) (by omega) (by simp)
  simp only [if_neg b]; exact hw _ _ _ (by omega) (by omega) (by omega) (by simp)

private theorem rows (q v : ℕ) (w : ℕ → ℕ → ℕ → ℤ)
    (w2 : ∀ a b c, w a (b+q) c = w a b c)
    (w3 : ∀ a b c, w a b (c+q) = w a b c)
    (U : ℕ → ℤ)
    (hu : ∀ j, U j = ∑ i ∈ range j, if j < v then w i j v
      else if i < v then w i v (j+1) else w v (i+1) (j+1))
    (j : ℕ) (hj : v ≤ j) : U (j+q+q) - U (j+q) = U (j+q) - U j := by
  have diff (m : ℕ) (hm : v ≤ m) :
      U (m+q) - U m = ∑ i ∈ range q, w v (m+i+1) (m+1) := by
    rw [hu (m+q), hu m, sum_range_add]
    simp only [if_neg (show ¬m+q < v by omega), if_neg (not_lt.mpr hm),
      show m+q+1 = m+1+q by omega,w3]
    rw [add_sub_cancel_left]
    refine sum_congr rfl fun i _ => ?_
    rw [if_neg (by omega)]
  rw [diff _ (by omega), diff _ hj]
  refine sum_congr rfl fun i _ => ?_
  rw [show j+q+i+1 = j+i+1+q by omega, show j+q+1 = j+1+q by omega, w2,w3]

private theorem extrapolate (U : ℕ → ℤ) (v q n : ℕ) (hv : v ≤ n)
    (hu : ∀ j, v ≤ j → U (j+q+q) - U (j+q) = U (j+q) - U j)
    (h3 : q % 3 ≠ 0)
    (hz : ∀ i : ℕ, i ≤ 8 → 3 ∣ n+i*q+1 → ∑ j ∈ range (n+i*q), U j = 0) :
    ∑ j ∈ range n, U j = 0 := by
  let X := fun i : ℕ => ∑ j ∈ range (n+i*q), U j
  have recu (i : ℕ) : X (i+3) - X (i+2) - (X (i+2) - X (i+1)) =
      X (i+2) - X (i+1) - (X (i+1) - X i) := by
    have d (a : ℕ) : X (a+1) - X a = ∑ t ∈ range q, U (n+a*q+t) := by
      dsimp [X]
      rw [Nat.succ_mul, ← Nat.add_assoc,sum_range_add,add_sub_cancel_left]
    rw [d (i+2),d (i+1),d i,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [show n+(i+2)*q+t = n+i*q+t+q+q by ring,
        show n+(i+1)*q+t = n+i*q+t+q by ring]
    exact hu _ (by omega)
  have rep (i : ℕ) (hi : 3 ∣ n+i*q+1) (m : ℕ) (hm : i+3*m ≤ 8) : X (i+3*m) = 0 := by
    apply hz _ hm
    rw [show n+(i+3*m)*q+1 = n+i*q+1+3*(m*q) by ring]
    exact dvd_add hi (dvd_mul_right 3 _)
  suffices h0 : X 0 = 0 by simpa [X] using h0
  have cases3 : 3 ∣ n+0*q+1 ∨ 3 ∣ n+1*q+1 ∨ 3 ∣ n+2*q+1 := by
    have hq : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases hq with hq|hq <;> rcases hn with hn|hn|hn <;> omega
  rcases cases3 with h|h|h
  · exact hz 0 (by decide) h
  · have a : X 1 = 0 := hz _ (by decide) h
    have b : X 4 = 0 := rep 1 h 1 (by decide)
    have c : X 7 = 0 := rep 1 h 2 (by decide)
    linarith only [a,b,c,recu 0,recu 1,recu 2,recu 3,recu 4]
  · have a : X 2 = 0 := hz _ (by decide) h
    have b : X 5 = 0 := rep 2 h 1 (by decide)
    have c : X 8 = 0 := rep 2 h 2 (by decide)
    linarith only [a,b,c,recu 0,recu 1,recu 2,recu 3,recu 4,recu 5]

private theorem clash (q : ℕ) (hq : 1 < q) (w : ℕ → ℕ → ℕ → ℤ)
    (w1 : ∀ a b c, w (a+q) b c = w a b c)
    (w2 : ∀ a b c, w a (b+q) c = w a b c)
    (w3 : ∀ a b c, w a b (c+q) = w a b c)
    (lo : ∀ a b c, -1 ≤ w a b c)
    (hit : w 0 1 1 = (q : ℤ)-1)
    (tail : ∀ v j, (v = 1 ∨ v = q+1) → v ≤ j → q ≤ j → j ≤ q+q → q ∣ j →
      (∑ i ∈ range j, if i < v then w i v (j+1) else w v (i+1) (j+1)) = 0) :
    False := by
  have hA := tail 1 q (.inl rfl) (by omega) le_rfl (by omega) (dvd_refl q)
  have hB := tail 1 (q+q) (.inl rfl) (by omega) (by omega) le_rfl (dvd_add (dvd_refl q) (dvd_refl q))
  have hC := tail (q+1) (q+q) (.inr rfl) (by omega) (by omega)
    le_rfl (dvd_add (dvd_refl q) (dvd_refl q))
  rw [show q+1=1+q by omega] at hA
  rw [show q+q+1=1+q+q by omega] at hB hC
  simp only [w3] at hA hB hC
  rw [sum_range_add, hA, zero_add] at hB
  have row : (∑ i ∈ range q, w 1 (i+1) 1) = 0 := by
    refine Eq.trans (sum_congr rfl ?_) hB
    intro i _
    rw [if_neg (by omega),show q+i+1=i+1+q by omega,w2]
  have same : w 1 1 1 = w 0 1 1 := by
    rw [← Nat.sub_add_cancel (show 1 ≤ q by omega),sum_range_succ'] at row hA
    simp only [Nat.lt_one_iff, Nat.succ_ne_zero, if_false,if_true,
      Nat.zero_add] at row hA
    linarith only [row,hA]
  have col : (∑ i ∈ range q, w i 1 1) = 0 := by
    rw [sum_range_add] at hC
    have hleft : (∑ i ∈ range q, if i < q+1 then w i (q+1) 1 else w (q+1) (i+1) 1) =
        ∑ i ∈ range q, w i 1 1 := by
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      rw [if_pos (by omega),add_comm q 1,w2]
    have hright : (∑ i ∈ range q, if q+i < q+1 then w (q+i) (q+1) 1
        else w (q+1) (q+i+1) 1) = 0 := by
      refine Eq.trans (sum_congr rfl ?_) hA
      intro i _
      rw [show q+1=1+q by omega,
        show q+i+1=i+1+q by omega,add_comm q i,w1,w2,w1,w2]
      simp only [Nat.add_lt_add_iff_right]
    rw [hleft,hright,add_zero] at hC
    exact hC
  have lower : (∑ i ∈ range (q-2), (-1 : ℤ)) ≤
      ∑ i ∈ range (q-2), w (2+i) 1 1 := sum_le_sum (fun i _ => lo _ _ _)
  simp only [sum_const, card_range,nsmul_eq_mul,mul_neg,mul_one] at lower
  have he : q = 2 + (q-2) := by omega
  conv at col => lhs; arg 1; arg 1; rw [he]
  rw [sum_range_add, sum_range_succ, sum_range_one,same,hit] at col
  omega

private theorem palette_dvd (n q : ℕ) (hq : q.Coprime 2)
    (hn : q ∣ n ∨ q ∣ (n-1)) : q ∣ M 3 (n+1) := by
  rw [palette]
  apply hq.dvd_of_dvd_mul_left
  have e : 2 * n.choose 2 = n * (n-1) := by
    cases n with
    | zero => simp
    | succ n =>
      have h := Nat.add_one_mul_choose_eq n 1
      rw [Nat.choose_one_right] at h
      rw [Nat.succ_sub_one,mul_comm 2]
      exact h.symm
  rw [e]
  exact hn.elim (fun h => dvd_mul_of_dvd_left h _) (fun h => dvd_mul_of_dvd_right h _)

theorem two_stars (f : (Fin 3 → ℕ) → ℤ)
    (hf : ∀ N : ℕ, 0 < N → 3 ∣ N → IsColoring 3 N f)
    (q : ℕ) (hq : 1 < q) (ho : q.Coprime 2) (h3 : q % 3 ≠ 0) :
    ¬ ∃ g : ℕ → ℕ → ℕ → Prop, ∀ a b c : ℕ, a < b → b < c → c ≤ 10*q+1 →
      (a = 1 ∨ b = 1 ∨ c = 1 ∨ a = q+1 ∨ b = q+1 ∨ c = q+1) →
      (g (a%q) (b%q) (c%q) ↔ f ![a,b,c] % (q : ℤ) = f ![0,1,q+1] % (q : ℤ)) := by
  classical
  rintro ⟨g,hg⟩
  let w := fun a b c : ℕ => (if g (a%q) (b%q) (c%q) then (q : ℤ) else 0) - 1
  have p1 (a b c) : w (a+q) b c = w a b c := by simp [w]
  have p2 (a b c) : w a (b+q) c = w a b c := by simp [w]
  have p3 (a b c) : w a b (c+q) = w a b c := by simp [w]
  have low (a b c) : -1 ≤ w a b c := by dsimp [w]; split <;> omega
  have hit : w 0 1 1 = (q : ℤ) - 1 := by
    rw [← p3, add_comm 1 q]
    have h := (hg 0 1 (q+1) (by omega) (by omega) (by omega) (by simp)).mpr rfl
    exact congrArg (fun x : ℤ => x-1) (if_pos h)
  apply clash q hq w p1 p2 p3 low hit
  intro v j hv hvj hj hj2 hd
  let U := fun m : ℕ => ∑ i ∈ range m, if m < v then w i m v
      else if i < v then w i v (m+1) else w v (i+1) (m+1)
  have hu := rows q v w p2 p3 U (fun _ => rfl)
  let r := (f ![0,1,q+1] % (q : ℤ)).toNat
  have er : (r : ℤ) = f ![0,1,q+1] % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hr : r < q := by
    have bound := Int.emod_lt_of_pos (f ![0,1,q+1]) (show 0 < (q : ℤ) by omega)
    omega
  have H (n : ℕ) (hn : n = j ∨ n = j+1) : ∑ t ∈ range n, U t = 0 := by
    apply extrapolate U v q n (by omega) hu h3
    intro i hi hh
    have hiq := Nat.mul_le_mul_right q hi
    have hdiv : q ∣ (n+i*q) ∨ q ∣ (n+i*q-1) := by
      rcases hn with rfl|rfl
      · exact .inl (dvd_add hd (dvd_mul_left q _))
      · right
        rw [show j+1+i*q-1=j+i*q by omega]
        exact dvd_add hd (dvd_mul_left q _)
    apply star f (n+i*q) v q r (by omega) (by omega) hq hr (palette_dvd _ _ ho hdiv)
      (hf _ (by omega) hh) w
    intro a b c hab hbc hcn he
    have eq := hg a b c hab hbc (by omega) (by omega)
    dsimp only [w]
    rw [er, if_congr eq rfl rfl]
  have h := H (j+1) (.inr rfl)
  rw [sum_range_succ, H j (.inl rfl), zero_add] at h
  simpa only [U,if_neg (not_lt.mpr hvj)] using h

/-- Higher uniformities. The residue modulo choose(2*k-1,k) must distinguish
two coordinatewise congruent inputs at every sufficiently divisible period.
Both inputs are drawn from the first (k+1)P vertices. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ f : (Fin k → ℕ) → ℤ,
    (∀ P : ℕ, 2*k ≤ P → k ∣ P → (k-1).factorial * k.multichoose k ∣ P →
      ∃ a b : Fin k → ℕ, StrictMono a ∧ StrictMono b ∧
        (∀ i, a i < (k+1)*P) ∧ (∀ i, b i < (k+1)*P) ∧
        (∀ i, a i % P = b i % P) ∧
        f a % (k.multichoose k:ℤ) ≠ f b % (k.multichoose k:ℤ)) →
    ¬ (∀ n : ℕ, 0 < n → k ∣ n → IsColoring k n f)

/-- Triples with a breakdown of residue dependence in just two stars, at each
modulus coprime to six. Only one projected color is tested. -/
def H2 : Prop :=
  ∀ f : (Fin 3 → ℕ) → ℤ,
    (∀ q : ℕ, 1 < q → q.Coprime 2 → q % 3 ≠ 0 →
      ¬ ∃ g : ℕ → ℕ → ℕ → Prop, ∀ a b c : ℕ, a < b → b < c → c ≤ 10*q+1 →
        (a = 1 ∨ b = 1 ∨ c = 1 ∨ a = q+1 ∨ b = q+1 ∨ c = q+1) →
        (g (a%q) (b%q) (c%q) ↔ f ![a,b,c] % (q : ℤ) = f ![0,1,q+1] % (q : ℤ))) →
    ¬ (∀ N : ℕ, 0 < N → 3 ∣ N → IsColoring 3 N f)

theorem main : H1 → H2 → type_of% @OMA.S_mo_390539.main := by
  intro h1 h2 k hk
  by_cases h : 4 ≤ k
  · rintro ⟨f,hf⟩
    exact h1 k h f (no_period hk f hf) hf
  have : k = 3 := by omega
  subst k
  rintro ⟨f,hf⟩
  exact h2 f (two_stars f hf) hf

end OMA.R_mo_390539_R3
