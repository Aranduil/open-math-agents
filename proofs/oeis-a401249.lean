import OMAStatements.S_oeis_a401249

-- Credit: @STARDUSTLC666

open Finset List OMA.S_oeis_a401249

private abbrev Dns (b : ℕ) : Prop := ∀ x, 1 ≤ x → x < b → ∃ y, y ∣ b ∧ x < y ∧ y ≤ 2 * x
private abbrev Far (A B : List ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ B, 2 * x < y

private lemma separated (L : List (List ℕ)) (hs : L.flatten.Pairwise (· ≤ ·))
    (hc : L.IsChain fun A B => ∃ ha hb, decide (B.head hb ≤ 2 * A.getLast ha) = false) :
    L.Pairwise Far := by
  induction L with
  | nil => simp
  | cons A tail ih =>
    have s := pairwise_append.1 (show (A ++ tail.flatten).Pairwise (· ≤ ·) from hs)
    refine pairwise_cons.2 ⟨fun C hC x hx y hy => ?_, ih s.2.1 hc.tail⟩
    cases tail with
    | nil => simp at hC
    | cons B rest =>
      obtain ⟨ha, hb, gap⟩ := (isChain_cons_cons.1 hc).1
      have g : 2 * A.getLast ha < B.head hb := by simpa using gap
      have xlast := s.1.rel_getLast hx
      have sb := pairwise_append.1 (show (B ++ rest.flatten).Pairwise (· ≤ ·) from s.2.1)
      have by' : B.head hb ≤ y := by
        rcases mem_cons.1 hC with rfl | hC
        · exact sb.1.rel_head hy
        · exact sb.2.2 _ (head_mem hb) _ (mem_flatten.2 ⟨C, hC, hy⟩)
      omega

private lemma cmpB {L : List (List ℕ)} (sep : L.Pairwise Far) {A B : List ℕ}
    (a : A ∈ L) (b : B ∈ L) : A = B ∨ Far A B ∨ Far B A := by
  induction L with
  | nil => simp at a
  | cons C rest ih =>
    obtain ⟨hd, tl⟩ := pairwise_cons.1 sep
    rcases mem_cons.1 a with rfl | ar <;> rcases mem_cons.1 b with rfl | br
    · exact .inl rfl
    · exact .inr (.inl (hd _ br))
    · exact .inr (.inr (hd _ ar))
    · exact ih tl ar br

private lemma schain (b a : ℕ) (tl : List ℕ) (st : a ≤ b)
    (ch : (a :: tl).IsChain fun x y => decide (y ≤ 2 * x) = true)
    (gap : ∀ x ∈ tl, x ≤ b ∨ 2 * b < x) : ∀ x ∈ a :: tl, x ≤ b := by
  induction tl generalizing a with
  | nil => simpa using st
  | cons y tl ih =>
    have near : y ≤ 2 * a := by simpa using (isChain_cons_cons.1 ch).1
    have sm := (gap y mem_cons_self).resolve_right (by omega)
    intro x hx; rcases mem_cons.1 hx with rfl | r
    · exact st
    · exact ih y sm ch.tail (fun z hz => gap z (mem_cons_of_mem _ hz)) x r

theorem OMA.solution : type_of% @OMA.S_oeis_a401249.main := by
  classical
  intro n hn
  have hn0 : n ≠ 0 := by omega
  have hfl : (blocks n).flatten = n.divisors.sort (· ≤ ·) := flatten_splitBy _ _
  have hmem : ∀ {x}, (∃ B ∈ blocks n, x ∈ B) ↔ x ∈ n.divisors := fun {x} => by
    rw [← mem_flatten, hfl, mem_sort]
  cases eq : blocks n with
  | nil => have h := hmem.2 (Nat.one_mem_divisors.2 hn0); simp [eq] at h
  | cons F L =>
    have hsep : (blocks n).Pairwise Far :=
      separated _ (hfl ▸ pairwise_sort _ _)
        (isChain_getLast_head_splitBy (fun x y : ℕ => decide (y ≤ 2 * x)) (n.divisors.sort (· ≤ ·)))
    have hcl : ∀ {B} (_ : B ∈ blocks n) {x y}, x ∈ B → y ∈ n.divisors → x ≤ 2 * y → y ≤ 2 * x → y ∈ B := by
      intro B hB x y hx hy xy yx
      obtain ⟨C, hC, cy⟩ := hmem.2 hy
      rcases cmpB hsep hB hC with rfl | bf | af
      · exact cy
      · exact (not_lt_of_ge yx (bf x hx y cy)).elim
      · exact (not_lt_of_ge xy (af y cy x hx)).elim
    have dmul : ∀ {b q}, Dns b → 0 < q → q ≤ 2 * b → Dns (b * q) := by
      intro b q db hq nr x hx lt
      by_cases s : x < b
      · obtain ⟨y, hy, g, l⟩ := db x hx s; exact ⟨y, hy.trans (dvd_mul_right _ _), g, l⟩
      by_cases nx : x < q
      · exact ⟨q, dvd_mul_left _ _, nx, by omega⟩
      obtain ⟨y, hy, g, l⟩ := db (x / q) ((Nat.le_div_iff_mul_le hq).2 (by omega))
        ((Nat.div_lt_iff_lt_mul hq).2 lt)
      exact ⟨y * q, Nat.mul_dvd_mul hy (dvd_refl _), (Nat.div_lt_iff_lt_mul hq).1 g,
        (Nat.mul_le_mul_right q l).trans <| (Nat.mul_assoc 2 _ _).le.trans <|
          Nat.mul_le_mul_left 2 (Nat.div_mul_le_self x q)⟩
    obtain ⟨b, mem, best⟩ := exists_max_image (n.divisors.filter Dns) id
      ⟨1, Finset.mem_filter.2 ⟨Nat.one_mem_divisors.2 hn0, fun _ _ _ => by omega⟩⟩
    obtain ⟨divis, db⟩ := Finset.mem_filter.1 mem
    obtain ⟨r, heq⟩ := (Nat.mem_divisors.1 divis).1
    have hb : 0 < b := Nat.pos_of_mem_divisors divis
    have far : ∀ q, q ∣ r → 1 < q → 2 * b < q := fun q hq lq => by
      by_contra! nr
      have hbq : b * q ≤ b := best _ (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨heq ▸ Nat.mul_dvd_mul_left b hq, hn0⟩,
        dmul db (by omega) nr⟩)
      have := Nat.mul_lt_mul_of_pos_left lq hb; omega
    have rp : 0 < r := by by_contra! h; simp [show r = 0 by omega] at heq; omega
    have whole : ∀ x, x ∣ n → ∃ t q, t ∣ b ∧ q ∣ r ∧ x = t * q := fun x hx =>
      exists_dvd_and_dvd_of_dvd_mul (heq ▸ hx)
    have spl : ∀ x, x ∣ n → x ∣ b ∨ 2 * b < x := fun x hx => by
      obtain ⟨t, q, ht, hq, rfl⟩ := whole x hx
      by_cases u : q = 1
      · exact .inl (by simpa [u] using ht)
      · exact .inr ((far q hq (by have := Nat.pos_of_dvd_of_pos hq rp; omega)).trans_le
          (Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_dvd_of_pos ht hb) (Nat.pos_of_dvd_of_pos hq rp)) (dvd_mul_left q t)))
    have hF : F ∈ blocks n := eq ▸ mem_cons_self
    have ne0 : [] ∉ blocks n := nil_notMem_splitBy _ _
    have hs : (blocks n).flatten.Pairwise (· ≤ ·) := hfl ▸ pairwise_sort _ _
    have hnd : (blocks n).flatten.Nodup := hfl ▸ sort_nodup _ _
    have mdvd : ∀ {C}, C ∈ blocks n → ∀ {x}, x ∈ C → x ∣ n := fun {_} hC {_} hx =>
      (Nat.mem_divisors.1 (hmem.1 ⟨_, hC, hx⟩)).1
    have first : ∀ x ∈ F, x ∣ b := by
      cases F with
      | nil => exact (ne0 hF).elim
      | cons a l =>
        have one : 1 ∈ (blocks n).flatten := hfl ▸ (n.divisors.mem_sort _).2 (Nat.one_mem_divisors.2 hn0)
        rw [eq] at hs one
        have low : a ≤ 1 := hs.rel_head one
        have bnd := schain b a l (by omega) (isChain_of_mem_splitBy hF) fun x hx =>
          (spl x (mdvd hF (mem_cons_of_mem a hx))).imp (Nat.le_of_dvd hb) id
        exact fun x hx => (spl x (mdvd hF hx)).resolve_right (by have := bnd x hx; omega)
    let f (B : List ℕ) := B.countP (fun d => decide (Odd d))
    have least : ∀ B ∈ blocks n, f F ≤ f B := fun B hB => by
      obtain ⟨x, hx⟩ := exists_mem_of_ne_nil B fun e => ne0 (e ▸ hB)
      obtain ⟨t, q, dt, dq, ex⟩ := whole x (mdvd hB hx)
      have qp := Nat.pos_of_dvd_of_pos dq rp
      have ho : Odd q := by
        by_contra h
        have := far 2 ((even_iff_two_dvd.1 (Nat.not_odd_iff_even.1 h)).trans dq) (by decide); omega
      have prod : ∀ s, s ∣ b → q * s ∈ n.divisors := fun s ds =>
        Nat.mem_divisors.2 ⟨by rw [heq, Nat.mul_comm q]; exact Nat.mul_dvd_mul ds dq, hn0⟩
      obtain ⟨C, hC, cq⟩ := hmem.2 (show q ∈ n.divisors by simpa using prod 1 (one_dvd _))
      have copies : ∀ s, s ∣ b → q * s ∈ C := fun s ds => by
        induction s using Nat.strong_induction_on with
        | h y ih =>
          have yp := Nat.pos_of_dvd_of_pos ds hb
          by_cases y1 : y = 1
          · simpa [y1] using cq
          obtain ⟨u, hu, bestu⟩ := exists_max_image (b.divisors.filter (· < y)) id
            ⟨1, Finset.mem_filter.2 ⟨Nat.one_mem_divisors.2 hb.ne', by omega⟩⟩
          obtain ⟨mu, ltu⟩ := Finset.mem_filter.1 hu
          have du := (Nat.mem_divisors.1 mu).1
          obtain ⟨v, dv, uv, vu⟩ := db u (Nat.pos_of_mem_divisors mu) (ltu.trans_le (Nat.le_of_dvd hb ds))
          have yv : y ≤ v := by
            by_contra! vy
            have : v ≤ u := bestu v (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨dv, hb.ne'⟩, vy⟩); omega
          exact hcl hC (ih u ltu du) (prod y ds) (by nlinarith [Nat.mul_le_mul_left q ltu.le])
            (by nlinarith [Nat.mul_le_mul_left q (yv.trans vu)])
      have inC : x ∈ C := by simpa [ex, Nat.mul_comm] using copies t dt
      have same : C = B := by
        rcases cmpB hsep hC hB with h | h | h
        · exact h
        · have := h x inC x hx; omega
        · have := h x hx x inC; omega
      have nd : ∀ {M}, M ∈ blocks n → M.Nodup := fun m => (pairwise_flatten.1 hnd).1 _ m
      let p (d : ℕ) := decide (Odd d)
      have sub : (F.filter p).toFinset.image (q * ·) ⊆ (B.filter p).toFinset := by
        intro v hv; obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
        have hy' : y ∈ F ∧ Odd y := by simpa [p] using hy
        simpa [p] using (⟨same ▸ copies y (first y hy'.1), ho.mul hy'.2⟩ : q * y ∈ B ∧ Odd (q * y))
      have cnt := card_le_card sub
      rw [card_image_of_injective _ fun _ _ e => Nat.eq_of_mul_eq_mul_left qp e] at cnt
      simpa only [f, p, toFinset_card_of_nodup ((nd hF).filter p),
        toFinset_card_of_nodup ((nd hB).filter p), countP_eq_length_filter] using cnt
    have val : ((F :: L).map f).min? = some (f F) := min?_eq_some_iff.2
      ⟨mem_map.2 ⟨F, mem_cons_self, rfl⟩, fun z hz => by obtain ⟨B, hB, rfl⟩ := mem_map.1 hz; exact least B (eq ▸ hB)⟩
    unfold A401249 A384225; rw [eq]; change (((F :: L).map f).min?).getD 0 = f F; rw [val]; rfl
