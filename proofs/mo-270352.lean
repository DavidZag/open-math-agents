import OMAStatements.S_mo_270352
import Mathlib

/-
A known result, formalized. The inductive step (replace each point (x, y) by (x, (y - y0) / (x - x0)), which
lowers the degree by one) is the hint Terence Tao gave in a comment on the question,
https://mathoverflow.net/questions/270352 . The base case d = 1 is the Sylvester-Gallai theorem, proved here by
Kelly's minimal-distance argument with vertical distance. The statement appears to be the contrapositive of the
theorem of P. B. Borwein, On Sylvester's problem and Haar spaces, Pacific J. Math. 109 (1983), 275-278.
-/

namespace OMA.W_mo_270352

open Polynomial

lemma dev_eq (a b δ r u w yr yu yw : ℝ) (hwr : w - r ≠ 0)
    (hu : yu = a * u + b) (hw : yw = a * w + b) (hr : yr = a * r + b + δ) :
    yu - yr - (yw - yr) / (w - r) * (u - r) = -δ * ((w - u) / (w - r)) := by
  subst hu hw hr
  field_simp
  ring

lemma base_line (A : Finset ℝ) (y : ℝ → ℝ) (hcard : 2 ≤ A.card)
    (hline : ∀ a b : ℝ, ∀ p ∈ A, ∀ q ∈ A, p ≠ q → y p = a * p + b → y q = a * q + b →
      ∃ s ∈ A, s ≠ p ∧ s ≠ q ∧ y s = a * s + b) :
    ∃ a b : ℝ, ∀ x ∈ A, y x = a * x + b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ × ℝ × ℝ → ℝ, ∀ p q r : ℝ,
      m (p, q, r) = |y r - y p - (y q - y p) / (q - p) * (r - p)| :=
    ⟨fun t => |y t.2.2 - y t.1 - (y t.2.1 - y t.1) / (t.2.1 - t.1) * (t.2.2 - t.1)|,
      fun _ _ _ => rfl⟩
  have hne : ((A ×ˢ A ×ˢ A).filter
      (fun t : ℝ × ℝ × ℝ => t.1 ≠ t.2.1 ∧ m t ≠ 0)).Nonempty := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
    obtain ⟨r, hr, hry⟩ := hcon ((y q - y p) / (q - p)) (y p - (y q - y p) / (q - p) * p)
    refine ⟨(p, q, r), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨by simp [hp, hq, hr], hpq, ?_⟩
    rw [hmdef]
    intro h0
    apply hry
    have h1 := abs_eq_zero.mp h0
    linarith
  obtain ⟨⟨p, q, r⟩, ht, hmin⟩ := Finset.exists_min_image _ m hne
  simp only [Finset.mem_filter, Finset.mem_product, ne_eq] at ht
  obtain ⟨⟨hp, hq, hr⟩, hpq, hm⟩ := ht
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (y q - y p) / (q - p) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = y p - a * p := ⟨_, rfl⟩
  have hyp : y p = a * p + b := by rw [hb]; ring
  have hyq : y q = a * q + b := by
    rw [hb, ha]; field_simp; ring
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = y r - (a * r + b) := ⟨_, rfl⟩
  have hyr : y r = a * r + b + δ := by rw [hδ]; ring
  have hmpqr : m (p, q, r) = |δ| := by
    rw [hmdef, hδ, hb, ha]; congr 1; ring
  have hδ0 : δ ≠ 0 := by
    intro h0; apply hm; rw [hmpqr, h0, abs_zero]
  obtain ⟨s, hs, hsp, hsq, hys⟩ := hline a b p hp q hq hpq hyp hyq
  have hr_off : ∀ z : ℝ, y z = a * z + b → z ≠ r := by
    intro z hz hzr
    apply hδ0
    rw [hδ, ← hzr, hz]; ring
  have fin : ∀ u ∈ A, ∀ w ∈ A, y u = a * u + b → y w = a * w + b →
      ((r < u ∧ u < w) ∨ (w < u ∧ u < r)) → False := by
    intro u hu w hw hyu hyw hbet
    have hwr : w - r ≠ 0 := by
      rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact sub_ne_zero.mpr (lt_trans h1 h2).ne'
      · exact sub_ne_zero.mpr (lt_trans h1 h2).ne
    have hdev := dev_eq a b δ r u w (y r) (y u) (y w) hwr hyu hyw hyr
    have hfrac : 0 < (w - u) / (w - r) ∧ (w - u) / (w - r) < 1 := by
      rcases hbet with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hpos : 0 < w - r := by linarith
        constructor
        · apply div_pos <;> linarith
        · rw [div_lt_one hpos]; linarith
      · have hneg : w - r < 0 := by linarith
        constructor
        · apply div_pos_of_neg_of_neg <;> linarith
        · rw [div_lt_one_of_neg hneg]; linarith
    have hmval : m (r, w, u) = |δ| * ((w - u) / (w - r)) := by
      rw [hmdef, hdev, abs_mul, abs_neg, abs_of_pos hfrac.1]
    have hδpos : 0 < |δ| := abs_pos.mpr hδ0
    have hlt : m (r, w, u) < m (p, q, r) := by
      rw [hmval, hmpqr]
      nlinarith [hfrac.2]
    have hmem : (r, w, u) ∈ (A ×ˢ A ×ˢ A).filter
        (fun t : ℝ × ℝ × ℝ => t.1 ≠ t.2.1 ∧ m t ≠ 0) := by
      rw [Finset.mem_filter]
      refine ⟨by simp [hr, hw, hu], ?_, ?_⟩
      · exact (sub_ne_zero.mp hwr).symm
      · rw [hmval]; exact (mul_pos hδpos hfrac.1).ne'
    exact absurd (hmin _ hmem) (not_le.mpr hlt)
  have below : ∀ u ∈ A, ∀ w ∈ A, y u = a * u + b → y w = a * w + b → u ≠ w →
      u < r → w < r → False := by
    intro u hu w hw hyu hyw huw hur hwr
    rcases lt_or_gt_of_ne huw with h | h
    · exact fin w hw u hu hyw hyu (Or.inr ⟨h, hwr⟩)
    · exact fin u hu w hw hyu hyw (Or.inr ⟨h, hur⟩)
  have above : ∀ u ∈ A, ∀ w ∈ A, y u = a * u + b → y w = a * w + b → u ≠ w →
      r < u → r < w → False := by
    intro u hu w hw hyu hyw huw hur hwr
    rcases lt_or_gt_of_ne huw with h | h
    · exact fin u hu w hw hyu hyw (Or.inl ⟨hur, h⟩)
    · exact fin w hw u hu hyw hyu (Or.inl ⟨hwr, h⟩)
  have hpr : p ≠ r := hr_off p hyp
  have hqr : q ≠ r := hr_off q hyq
  have hsr : s ≠ r := hr_off s hys
  rcases lt_or_gt_of_ne hpr with hp' | hp'
  · rcases lt_or_gt_of_ne hqr with hq' | hq'
    · exact below p hp q hq hyp hyq hpq hp' hq'
    · rcases lt_or_gt_of_ne hsr with hs' | hs'
      · exact below p hp s hs hyp hys (Ne.symm hsp) hp' hs'
      · exact above q hq s hs hyq hys (Ne.symm hsq) hq' hs'
  · rcases lt_or_gt_of_ne hqr with hq' | hq'
    · rcases lt_or_gt_of_ne hsr with hs' | hs'
      · exact below q hq s hs hyq hys (Ne.symm hsq) hq' hs'
      · exact above p hp s hs hyp hys (Ne.symm hsp) hp' hs'
    · exact above p hp q hq hyp hyq hpq hp' hq'

lemma base (A : Finset ℝ) (y : ℝ → ℝ) (hcard : 1 + 1 ≤ A.card)
    (h : ∀ P : ℝ[X], P.natDegree ≤ 1 →
      1 + 1 ≤ (A.filter (fun x => P.eval x = y x)).card →
      1 + 2 ≤ (A.filter (fun x => P.eval x = y x)).card) :
    ∃ P : ℝ[X], P.natDegree ≤ 1 ∧ ∀ x ∈ A, P.eval x = y x := by
  have hline : ∀ a b : ℝ, ∀ p ∈ A, ∀ q ∈ A, p ≠ q → y p = a * p + b → y q = a * q + b →
      ∃ s ∈ A, s ≠ p ∧ s ≠ q ∧ y s = a * s + b := by
    intro a b p hp q hq hpq hyp hyq
    have hdeg : (C a * X + C b : ℝ[X]).natDegree ≤ 1 := natDegree_linear_le
    have hsub : ({p, q} : Finset ℝ) ⊆
        A.filter (fun x => (C a * X + C b : ℝ[X]).eval x = y x) := by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_filter]
      rcases hz with rfl | rfl
      · exact ⟨hp, by simp [hyp]⟩
      · exact ⟨hq, by simp [hyq]⟩
    have h2 : 1 + 1 ≤ (A.filter (fun x => (C a * X + C b : ℝ[X]).eval x = y x)).card := by
      calc 1 + 1 = ({p, q} : Finset ℝ).card := (Finset.card_pair hpq).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h3 := h _ hdeg h2
    have hlt : ({p, q} : Finset ℝ).card <
        (A.filter (fun x => (C a * X + C b : ℝ[X]).eval x = y x)).card := by
      rw [Finset.card_pair hpq]; omega
    obtain ⟨s, hs, hsn⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_filter] at hs
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hsn
    refine ⟨s, hs.1, hsn.1, hsn.2, ?_⟩
    have h4 := hs.2
    simp only [eval_add, eval_mul, eval_C, eval_X] at h4
    linarith
  obtain ⟨a, b, hab⟩ := base_line A y hcard hline
  refine ⟨C a * X + C b, natDegree_linear_le, fun x hx => ?_⟩
  simp [hab x hx]

theorem gen (d : ℕ) (hd : 1 ≤ d) : ∀ (A : Finset ℝ) (y : ℝ → ℝ), d + 1 ≤ A.card →
    (∀ P : ℝ[X], P.natDegree ≤ d →
      d + 1 ≤ (A.filter (fun x => P.eval x = y x)).card →
      d + 2 ≤ (A.filter (fun x => P.eval x = y x)).card) →
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ x ∈ A, P.eval x = y x := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro A y hcard h
    exact base A y hcard h
  | succ d hd ih =>
    intro A y hcard h
    have hpos : 0 < A.card := by omega
    obtain ⟨x0, hx0⟩ := Finset.card_pos.mp hpos
    obtain ⟨y', hy'⟩ : ∃ y' : ℝ → ℝ, ∀ x, y' x = (y x - y x0) / (x - x0) :=
      ⟨_, fun _ => rfl⟩
    have hdeg : ∀ Q : ℝ[X], Q.natDegree ≤ d →
        (C (y x0) + (X - C x0) * Q).natDegree ≤ d + 1 := by
      intro Q hQ
      refine (natDegree_add_le _ _).trans ?_
      rw [natDegree_C]
      refine max_le (Nat.zero_le _) ?_
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_sub_C]
      omega
    have hiff : ∀ Q : ℝ[X], ∀ x, x ≠ x0 →
        ((C (y x0) + (X - C x0) * Q).eval x = y x ↔ Q.eval x = y' x) := by
      intro Q x hx
      have hne : x - x0 ≠ 0 := sub_ne_zero.mpr hx
      rw [hy']
      simp only [eval_add, eval_C, eval_mul, eval_sub, eval_X]
      rw [eq_div_iff hne]
      constructor <;> intro h <;> linarith
    have hset : ∀ Q : ℝ[X],
        A.filter (fun x => (C (y x0) + (X - C x0) * Q).eval x = y x)
          = insert x0 ((A.erase x0).filter (fun x => Q.eval x = y' x)) := by
      intro Q
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, Finset.mem_erase]
      by_cases hx : x = x0
      · rw [hx]
        simp [hx0]
      · rw [hiff Q x hx]
        simp [hx]
    have hcardset : ∀ Q : ℝ[X],
        (A.filter (fun x => (C (y x0) + (X - C x0) * Q).eval x = y x)).card
          = ((A.erase x0).filter (fun x => Q.eval x = y' x)).card + 1 := by
      intro Q
      rw [hset Q, Finset.card_insert_of_notMem]
      simp
    obtain ⟨Q, hQdeg, hQ⟩ := ih (A.erase x0) y'
      (by rw [Finset.card_erase_of_mem hx0]; omega)
      (by
        intro Q hQd hQc
        have h1 := h _ (hdeg Q hQd) (by rw [hcardset Q]; omega)
        rw [hcardset Q] at h1
        omega)
    refine ⟨C (y x0) + (X - C x0) * Q, hdeg Q hQdeg, fun x hx => ?_⟩
    by_cases hxx : x = x0
    · rw [hxx]; simp
    · rw [hiff Q x hxx]
      exact hQ x (Finset.mem_erase.mpr ⟨hxx, hx⟩)

end OMA.W_mo_270352

theorem OMA.solution : type_of% @OMA.S_mo_270352.main := by
  intro d hd S hcard hx h
  have hinj : Set.InjOn Prod.fst (S : Set (ℝ × ℝ)) := fun p hp q hq hpq => hx p hp q hq hpq
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ, ∀ p ∈ S, y p.1 = p.2 := by
    classical
    refine ⟨fun x => if hx' : ∃ p ∈ S, p.1 = x then (Classical.choose hx').2 else 0, ?_⟩
    intro p hp
    have hex : ∃ q ∈ S, q.1 = p.1 := ⟨p, hp, rfl⟩
    show (if hx' : ∃ q ∈ S, q.1 = p.1 then (Classical.choose hx').2 else 0) = p.2
    rw [dif_pos hex]
    have hspec := Classical.choose_spec hex
    rw [hx _ hspec.1 p hp hspec.2]
  have key := OMA.W_mo_270352.gen d hd (S.image Prod.fst) y
    (by rw [Finset.card_image_of_injOn hinj]; exact hcard) ?_
  · obtain ⟨P, hP, hPe⟩ := key
    refine ⟨P, hP, fun p hp => ?_⟩
    rw [hPe p.1 (Finset.mem_image_of_mem _ hp), hy p hp]
  · intro P hPd hPc
    have hsub : (S.image Prod.fst).filter (fun x => P.eval x = y x) ⊆
        (S.filter (fun p => P.eval p.1 = p.2)).image Prod.fst := by
      intro x hx'
      rw [Finset.mem_filter, Finset.mem_image] at hx'
      obtain ⟨⟨p, hp, rfl⟩, hpe⟩ := hx'
      rw [Finset.mem_image]
      refine ⟨p, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨hp, by rw [hpe, hy p hp]⟩
    have hc1 : d + 1 ≤ (S.filter (fun p => P.eval p.1 = p.2)).card :=
      hPc.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hc1
    have hTS : T ⊆ S := hTsub.trans (Finset.filter_subset _ _)
    obtain ⟨q, hqS, hqT, hqe⟩ := h T hTS hTcard P hPd
      (fun p hp => (Finset.mem_filter.mp (hTsub hp)).2)
    have hinsS : insert q T ⊆ S := Finset.insert_subset hqS hTS
    have hsub2 : (insert q T).image Prod.fst ⊆
        (S.image Prod.fst).filter (fun x => P.eval x = y x) := by
      intro x hx'
      rw [Finset.mem_image] at hx'
      obtain ⟨p, hp, rfl⟩ := hx'
      have hpS : p ∈ S := hinsS hp
      have hpe : P.eval p.1 = p.2 := by
        rcases Finset.mem_insert.mp hp with hpq | hp'
        · rw [hpq]; exact hqe
        · exact (Finset.mem_filter.mp (hTsub hp')).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_image_of_mem _ hpS, by rw [hpe, hy p hpS]⟩
    have hc2 : ((insert q T).image Prod.fst).card = d + 2 := by
      rw [Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr hinsS)),
        Finset.card_insert_of_notMem hqT, hTcard]
    calc d + 2 = ((insert q T).image Prod.fst).card := hc2.symm
      _ ≤ _ := Finset.card_le_card hsub2
