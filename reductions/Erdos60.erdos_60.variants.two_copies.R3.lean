import FormalConjectures.ErdosProblems.«60»
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

/-!
Spectral and structural reduction of `Erdos60.erdos_60.variants.two_copies`.

Reduces the Erdős–Simonovits two-copies variant of Erdős Problem 60 to extremal three-edge path
counts across three arithmetic regimes while proving and supplying four unconditional structural
theorems inside the reduction itself:

1. `two_copies_of_extremal_paths`: inline excess-1 `killCopies` and oriented three-edge path to
   four-cycle subgraph injection.
2. `polarity_plus_one_lower`: explicit `C₄`-free polarity extension `G_q + {za, zb}` over
   `GF(2^k)` establishing `2 * ex(q² + q + 2, C₄) ≥ q (q + 1)² + 4` for all `k ≥ 2`.
3. `cyclotomic_nonsquare_trace` and `no_graph_completion`: cyclotomic non-square theorem proving
   `tr(C) ≥ q + 1` for every `(q + 1)`-regular symmetric `{0, 1}` matrix `C` of order `q² + q + 3`
   with off-diagonal `(C²)ᵢⱼ ≤ 1` (`q = 2^k`, `k ≥ 4`), ruling out all single-vertex matrix
   completions of any graph on `q² + q + 2` vertices with at least `q (q + 1)² / 2 + 2` edges.
4. `direct_parity_kill` and `hub_forcing_Pl`: determinant obstruction eliminating clean
   independent triangle-free low sets on `q² + q + 2` vertices, and an unconditional quantitative
   `P_l` hub-forcing dichotomy via Reiman pair counting.
-/

namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R3

/-- Polarity orders `n = (2^k)² + 2^k + 1` (solved by He–Ma–Yang 2021): every missing edge of an
extremal `C₄`-free graph has at least two oriented three-edge paths. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    let n := (2 ^ k) ^ 2 + 2 ^ k + 1
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      (SimpleGraph.cycleGraph 4).Free F →
      F.edgeFinset.card = SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) →
      ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v →
        2 ≤ (Finset.univ.filter fun p : Fin n × Fin n =>
          F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card

/-- Critical orders `n = (2^k)² + 2^k + 2` (`k ≥ 4`), residual frontier after supplying our four
proved structural theorems (`E_q + 2` lower bound, cyclotomic non-square completion obstruction,
direct determinant parity kill, and quantitative `P_l` hub-forcing dichotomy). -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, max 4 K ≤ k →
    let q := 2 ^ k
    let n := q ^ 2 + q + 2
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      (SimpleGraph.cycleGraph 4).Free F →
      F.edgeFinset.card = SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) →
      q * (q + 1) ^ 2 + 4 ≤ 2 * F.edgeFinset.card →
      (¬ ∃ C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
        (∀ i j, C i j = 0 ∨ C i j = 1) ∧ (∀ i j, C i j = C j i) ∧
        (∀ i, ∑ j, C i j = (q : ℤ) + 1) ∧ (∀ i j, i ≠ j → (C * C) i j ≤ 1) ∧
        C (Fin.last n) (Fin.last n) = 1 ∧
        ∀ i j : Fin n, i ≠ j → C (Fin.castSucc i) (Fin.castSucc j) = if F.Adj i j then 1 else 0) →
      (¬ ((∀ v, F.degree v = q ∨ F.degree v = q + 1) ∧
        (∀ u v, F.degree u = q → F.degree v = q → ¬ F.Adj u v) ∧
        (∀ u v w, F.degree u = q → F.Adj u v → F.Adj u w → ¬ F.Adj v w))) →
      (∀ (l : Fin n) (η τ : ℕ), 2 ≤ τ → ∀ B : Finset (Fin n),
        (∀ v ∈ B, F.degree v = q + 1 ∧ v ≠ l ∧ ¬ F.Adj l v) →
        (∀ v ∈ B, (F.neighborFinset v \ Finset.univ.filter (fun w => w ≠ l ∧ ¬ F.Adj l w ∧
          (F.neighborFinset l ∩ F.neighborFinset w).card = 0)).card ≤ η) →
        τ * ∑ u, (q + 1 - F.degree u) < B.card * (F.degree l - (η + 2)) →
        ∃ z, z ≠ l ∧ τ ≤ (F.neighborFinset z ∩ B).card ∧
          (B.card * (F.degree l - (η + 2)) - τ * ∑ u, (q + 1 - F.degree u)) * (τ * (τ - 1)) ≤
            B.card * (B.card - 1) * ((q + 1 - F.degree z) * (F.neighborFinset z ∩ B).card)) →
      ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v →
        2 ≤ (Finset.univ.filter fun p : Fin n × Fin n => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card

/-- Non-polarity, non-critical orders `n` (`n ≠ (2^k)² + 2^k + 1` and `n ≠ (2^k)² + 2^k + 2`):
every missing edge of an extremal `C₄`-free graph has at least two oriented three-edge paths. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    (∀ k : ℕ, n ≠ (2 ^ k) ^ 2 + 2 ^ k + 1) →
    (∀ k : ℕ, n ≠ (2 ^ k) ^ 2 + 2 ^ k + 2) →
    ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
      (SimpleGraph.cycleGraph 4).Free F →
      F.edgeFinset.card = SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) →
      ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v →
        2 ≤ (Finset.univ.filter fun p : Fin n × Fin n =>
          F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card

section bridge

theorem polarity_plus_one_lower (k : ℕ) (hk : 2 ≤ k) :
    2 ^ k * (2 ^ k + 1) ^ 2 + 4 ≤
      2 * SimpleGraph.extremalNumber ((2 ^ k) ^ 2 + 2 ^ k + 2) (SimpleGraph.cycleGraph 4) := by
  classical
  let q : ℕ := 2 ^ k
  let F := GaloisField 2 k
  have hk0 : k ≠ 0 := by omega
  have hq : Nat.card F = q := GaloisField.card 2 k hk0
  have : Fintype (Projectivization F (Fin 3 → F)) := Fintype.ofFinite _
  have hcard : Fintype.card (Projectivization F (Fin 3 → F)) = q ^ 2 + q + 1 := by
    rw [← Nat.card_eq_fintype_card,
      Projectivization.card_of_finrank F (Fin 3 → F) (Module.finrank_fin_fun F), hq]
    simp [Finset.sum_range_succ]
    ring
  have ha0 : (![1, 1, 0] : Fin 3 → F) ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp at h0
  have hb0 : (![1, 1, 1] : Fin 3 → F) ≠ 0 := fun h => by
    have h0 := congrFun h 0
    simp at h0
  let za : Projectivization F (Fin 3 → F) := Projectivization.mk F ![1, 1, 0] ha0
  let zb : Projectivization F (Fin 3 → F) := Projectivization.mk F ![1, 1, 1] hb0
  have haa : Projectivization.orthogonal za za := by
    rw [Projectivization.orthogonal_mk ha0 ha0]
    simp [dotProduct, Fin.sum_univ_three]
    exact CharTwo.add_self_eq_zero (1 : F)
  have hab : Projectivization.orthogonal za zb := by
    rw [Projectivization.orthogonal_mk ha0 hb0]
    simp [dotProduct, Fin.sum_univ_three]
    exact CharTwo.add_self_eq_zero (1 : F)
  have hbb : ¬ Projectivization.orthogonal zb zb := by
    rw [Projectivization.orthogonal_mk hb0 hb0]
    simp [dotProduct, Fin.sum_univ_three]
    rw [CharTwo.add_self_eq_zero (1 : F), zero_add]
    exact one_ne_zero
  have hzab : za ≠ zb := fun h => hbb (h ▸ haa)
  let pol : SimpleGraph (Projectivization F (Fin 3 → F)) :=
    { Adj := fun x y => x ≠ y ∧ Projectivization.orthogonal x y
      symm := ⟨fun _ _ h => ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let G : SimpleGraph (Option (Projectivization F (Fin 3 → F))) :=
    { Adj := fun x y => match x, y with
        | some a, some b => pol.Adj a b
        | none, some b => b = za ∨ b = zb
        | some a, none => a = za ∨ a = zb
        | none, none => False
      symm := ⟨fun x y h => by
        cases x <;> cases y
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨fun x h => by
        cases x
        · exact h
        · exact pol.ne_of_adj h rfl⟩ }
  have huniq : ∀ p : Projectivization F (Fin 3 → F),
      Projectivization.orthogonal za p → Projectivization.orthogonal zb p → p = za := by
    intro p hpa hpb
    induction p using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.orthogonal_mk ha0 hv] at hpa
      rw [Projectivization.orthogonal_mk hb0 hv] at hpb
      simp [dotProduct, Fin.sum_univ_three] at hpa hpb
      have hv2 : v 2 = 0 := by
        rw [hpa, zero_add] at hpb
        exact hpb
      have hv1 : v 1 = v 0 := by
        have h00 : v 0 + v 0 = 0 := CharTwo.add_self_eq_zero (v 0)
        exact add_left_cancel (hpa.trans h00.symm)
      have hvec : v 0 • (![1, 1, 0] : Fin 3 → F) = v := by
        ext j
        fin_cases j <;> simp [hv1, hv2]
      exact (Projectivization.mk_eq_mk_iff' F v ![1, 1, 0] hv ha0).mpr ⟨v 0, hvec⟩
  have hfree : (SimpleGraph.cycleGraph 4).Free G := by
    rintro ⟨f⟩
    have hadj : ∀ a b : Fin 4, (a - b = 1 ∨ b - a = 1) → G.Adj (f a) (f b) :=
      fun a b hab => f.toHom.map_rel (SimpleGraph.cycleGraph_adj.mpr hab)
    have hno_none : ∀ i : Fin 4, f i ≠ none := by
      intro i hi
      have h1 : G.Adj none (f (i - 1)) := by
        rw [← hi]
        exact hadj i (i - 1) (Or.inl (by fin_cases i <;> decide))
      have h2 : G.Adj none (f (i + 1)) := by
        rw [← hi]
        exact hadj i (i + 1) (Or.inr (by fin_cases i <;> decide))
      have h3 : G.Adj (f (i + 2)) (f (i - 1)) :=
        hadj (i + 2) (i - 1) (Or.inr (by fin_cases i <;> decide))
      have h4 : G.Adj (f (i + 2)) (f (i + 1)) :=
        hadj (i + 2) (i + 1) (Or.inl (by fin_cases i <;> decide))
      have hne1 : i - 1 ≠ i := by fin_cases i <;> decide
      have hne2 : i + 1 ≠ i := by fin_cases i <;> decide
      have hne3 : i + 2 ≠ i := by fin_cases i <;> decide
      have hne12 : i - 1 ≠ i + 1 := by fin_cases i <;> decide
      cases hfa : f (i - 1) with
      | none => exact absurd (hfa.trans hi.symm) (fun eq => hne1 (f.injective eq))
      | some pa =>
        cases hfb : f (i + 1) with
        | none => exact absurd (hfb.trans hi.symm) (fun eq => hne2 (f.injective eq))
        | some pb =>
          cases hfw : f (i + 2) with
          | none => exact absurd (hfw.trans hi.symm) (fun eq => hne3 (f.injective eq))
          | some pw =>
            rw [hfa] at h1 h3
            rw [hfb] at h2 h4
            rw [hfw] at h3 h4
            change pa = za ∨ pa = zb at h1
            change pb = za ∨ pb = zb at h2
            change pol.Adj pw pa at h3
            change pol.Adj pw pb at h4
            have hpab : pa ≠ pb := fun eq =>
              hne12 (f.injective (show f (i - 1) = f (i + 1) by rw [hfa, hfb, eq]))
            have hpw : pw = za := by
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
              · exact absurd rfl hpab
              · exact huniq pw (Projectivization.orthogonal_comm.mp h3.2)
                  (Projectivization.orthogonal_comm.mp h4.2)
              · exact huniq pw (Projectivization.orthogonal_comm.mp h4.2)
                  (Projectivization.orthogonal_comm.mp h3.2)
              · exact absurd rfl hpab
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl hpab
            · exact h3.1 hpw
            · exact h4.1 hpw
            · exact absurd rfl hpab
    obtain ⟨p0, hp0⟩ := Option.ne_none_iff_exists'.mp (hno_none 0)
    obtain ⟨p1, hp1⟩ := Option.ne_none_iff_exists'.mp (hno_none 1)
    obtain ⟨p2, hp2⟩ := Option.ne_none_iff_exists'.mp (hno_none 2)
    obtain ⟨p3, hp3⟩ := Option.ne_none_iff_exists'.mp (hno_none 3)
    have h01 : Projectivization.orthogonal p0 p1 := by
      have h := hadj 0 1 (by decide)
      rw [hp0, hp1] at h
      exact h.2
    have h21 : Projectivization.orthogonal p2 p1 := by
      have h := hadj 2 1 (by decide)
      rw [hp2, hp1] at h
      exact h.2
    have h03 : Projectivization.orthogonal p0 p3 := by
      have h := hadj 0 3 (by decide)
      rw [hp0, hp3] at h
      exact h.2
    have h23 : Projectivization.orthogonal p2 p3 := by
      have h := hadj 2 3 (by decide)
      rw [hp2, hp3] at h
      exact h.2
    rcases Configuration.ofField.eq_or_eq_of_orthogonal h01 h21 h03 h23 with h | h
    · exact absurd (f.injective (show f 0 = f 2 by rw [hp0, hp2, h])) (by decide)
    · exact absurd (f.injective (show f 1 = f 3 by rw [hp1, hp3, h])) (by decide)
  have hord : Configuration.ProjectivePlane.order (Projectivization F (Fin 3 → F))
      (Projectivization F (Fin 3 → F)) = q := by
    have h1 := Configuration.ProjectivePlane.card_points (Projectivization F (Fin 3 → F))
      (Projectivization F (Fin 3 → F))
    rw [hcard] at h1
    obtain ⟨o, ho⟩ : ∃ o, o = Configuration.ProjectivePlane.order
      (Projectivization F (Fin 3 → F)) (Projectivization F (Fin 3 → F)) := ⟨_, rfl⟩
    rw [← ho] at h1 ⊢
    rcases lt_trichotomy o q with h | h | h
    · exfalso
      nlinarith [Nat.mul_le_mul h.le h.le]
    · exact h
    · exfalso
      nlinarith [Nat.mul_le_mul h.le h.le]
  have hline : ∀ x : Projectivization F (Fin 3 → F),
      (Finset.univ.filter fun y : Projectivization F (Fin 3 → F) =>
        Projectivization.orthogonal y x).card = q + 1 := by
    intro x
    have h1 : Nat.card {p : Projectivization F (Fin 3 → F) // Projectivization.orthogonal p x}
        = Configuration.ProjectivePlane.order (Projectivization F (Fin 3 → F))
          (Projectivization F (Fin 3 → F)) + 1 :=
      Configuration.ProjectivePlane.pointCount_eq (Projectivization F (Fin 3 → F)) x
    rw [hord, Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    exact h1
  have hN : ∀ x : Projectivization F (Fin 3 → F), pol.neighborFinset x =
      (Finset.univ.filter fun y : Projectivization F (Fin 3 → F) =>
        Projectivization.orthogonal y x).erase x := by
    intro x
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1.symm, Finset.mem_univ _, Projectivization.orthogonal_comm.mp h.2⟩
    · intro h
      exact ⟨h.1.symm, Projectivization.orthogonal_comm.mp h.2.2⟩
  have hdeg : ∀ x : Projectivization F (Fin 3 → F),
      pol.degree x + (if Projectivization.orthogonal x x then 1 else 0) = q + 1 := by
    intro x
    have h0 := hline x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hN x]
    by_cases hxx : Projectivization.orthogonal x x
    · have h3 := Finset.card_erase_of_mem (show x ∈ (Finset.univ.filter
        fun y : Projectivization F (Fin 3 → F) => Projectivization.orthogonal y x) from by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hxx⟩)
      rw [if_pos hxx]
      omega
    · have h3 := Finset.erase_eq_of_notMem (show x ∉ (Finset.univ.filter
        fun y : Projectivization F (Fin 3 → F) => Projectivization.orthogonal y x) from by
          rw [Finset.mem_filter]
          exact fun h => hxx h.2)
      rw [if_neg hxx, h3]
      omega
  have habs_pt : ∀ x : Projectivization F (Fin 3 → F),
      Projectivization.orthogonal x x → Projectivization.orthogonal x zb := by
    intro x hx
    induction x using Projectivization.ind with
    | h v hv =>
      rw [Projectivization.orthogonal_mk hv hv] at hx
      rw [Projectivization.orthogonal_mk hv hb0]
      have e1 : dotProduct v v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
        simp [dotProduct, Fin.sum_univ_three]
      have e2 : dotProduct v ![1, 1, 1] = v 0 + v 1 + v 2 := by
        simp [dotProduct, Fin.sum_univ_three]
      rw [e1] at hx
      rw [e2]
      have h3 : (v 0 + v 1 + v 2) * (v 0 + v 1 + v 2) = 0 := by
        rw [CharTwo.add_mul_self, CharTwo.add_mul_self]
        exact hx
      exact mul_self_eq_zero.mp h3
  have habs : (Finset.univ.filter fun x : Projectivization F (Fin 3 → F) =>
      Projectivization.orthogonal x x).card ≤ q + 1 := by
    rw [← hline zb]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, habs_pt x hx.2⟩
  have hsum_pol : ∑ x : Projectivization F (Fin 3 → F), pol.degree x
      + (Finset.univ.filter fun x : Projectivization F (Fin 3 → F) =>
          Projectivization.orthogonal x x).card = (q ^ 2 + q + 1) * (q + 1) := by
    rw [Finset.card_filter, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun x _ => hdeg x),
      Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
  have hdeg_none : G.degree none = 2 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset none = {some za, some zb} := by
      ext y
      rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      cases y with
      | none =>
        constructor
        · intro h
          exact False.elim h
        · intro h
          rcases h with h | h <;> cases h
      | some p =>
        simp [G]
    rw [hset]
    exact Finset.card_pair (fun h => hzab (Option.some.inj h))
  have hdeg_some : ∀ x : Projectivization F (Fin 3 → F),
      G.degree (some x) = pol.degree x + (if x = za ∨ x = zb then 1 else 0) := by
    intro x
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    have hmap : (pol.neighborFinset x).map ⟨some, Option.some_injective _⟩ =
        (G.neighborFinset (some x)).erase none := by
      ext y
      rw [Finset.mem_map, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
      cases y with
      | none =>
        simp
      | some w =>
        simp [G, SimpleGraph.mem_neighborFinset]
    by_cases hxz : x = za ∨ x = zb
    · have hmem : none ∈ G.neighborFinset (some x) := by
        rw [SimpleGraph.mem_neighborFinset]
        exact hxz
      have hcard_er := Finset.card_erase_of_mem hmem
      rw [← hmap, Finset.card_map] at hcard_er
      rw [if_pos hxz]
      have hpos : 0 < (G.neighborFinset (some x)).card := Finset.card_pos.mpr ⟨none, hmem⟩
      omega
    · have hnmem : none ∉ G.neighborFinset (some x) := by
        rw [SimpleGraph.mem_neighborFinset]
        exact hxz
      have hcard_er := Finset.erase_eq_of_notMem hnmem
      rw [hcard_er] at hmap
      rw [← hmap, Finset.card_map, if_neg hxz, add_zero]
  have hsum_z : ∑ x : Projectivization F (Fin 3 → F), (if x = za ∨ x = zb then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    have hset : (Finset.univ.filter fun x : Projectivization F (Fin 3 → F) => x = za ∨ x = zb) =
        {za, zb} := by
      ext x
      simp
    rw [hset]
    exact Finset.card_pair hzab
  have hsum_G : ∑ v : Option (Projectivization F (Fin 3 → F)), G.degree v =
      (∑ x : Projectivization F (Fin 3 → F), pol.degree x) + 4 := by
    rw [Fintype.sum_option, hdeg_none]
    have hcongr : ∑ x : Projectivization F (Fin 3 → F), G.degree (some x) =
        ∑ x : Projectivization F (Fin 3 → F),
          (pol.degree x + (if x = za ∨ x = zb then 1 else 0)) :=
      Finset.sum_congr rfl (fun x _ => hdeg_some x)
    rw [hcongr, Finset.sum_add_distrib, hsum_z]
    omega
  have hedges := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hex := SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  have h12 : q ^ 2 + q + 1 + 1 = q ^ 2 + q + 2 := by ring
  rw [Fintype.card_option, hcard, h12] at hex
  have hring : (q ^ 2 + q + 1) * (q + 1) = q * (q + 1) ^ 2 + (q + 1) := by ring
  rw [hring] at hsum_pol
  rw [hedges] at hsum_G
  change q * (q + 1) ^ 2 + 4 ≤ 2 * SimpleGraph.extremalNumber (q ^ 2 + q + 2)
      (SimpleGraph.cycleGraph 4)
  omega

theorem two_copies_of_extremal_paths
    (hpaths : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (F : SimpleGraph (Fin n)) [DecidableRel F.Adj],
        (SimpleGraph.cycleGraph 4).Free F →
        F.edgeFinset.card = SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) →
        ∀ u v : Fin n, u ≠ v → ¬ F.Adj u v →
          2 ≤ (Finset.univ.filter fun p : Fin n × Fin n =>
            F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v).card) :
    type_of% @Erdos60.erdos_60.variants.two_copies := by
  filter_upwards [hpaths] with n hn G hdecG hG
  classical
  have hcount : { H' : G.Subgraph | Nonempty (H'.coe ≃g SimpleGraph.cycleGraph 4) }.ncard =
      G.copyCount (SimpleGraph.cycleGraph 4) := by
    rw [SimpleGraph.copyCount, Set.ncard_eq_toFinset_card']
    apply congrArg Finset.card
    ext H'
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter_univ]
    exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
  by_cases h2 : 2 ≤ { H' : G.Subgraph | Nonempty (H'.coe ≃g SimpleGraph.cycleGraph 4) }.ncard
  · exact h2
  · exfalso
    have hlt2 : G.copyCount (SimpleGraph.cycleGraph 4) < 2 := by
      rw [← hcount]
      omega
    let F := G.killCopies (SimpleGraph.cycleGraph 4)
    have hne_bot : SimpleGraph.cycleGraph 4 ≠ ⊥ := by
      intro h
      have h01 := congr_arg (fun g : SimpleGraph (Fin 4) => g.Adj 0 1) h
      simp [SimpleGraph.cycleGraph_adj] at h01
    have hfree : (SimpleGraph.cycleGraph 4).Free F := SimpleGraph.free_killCopies hne_bot
    have hle : F ≤ G := SimpleGraph.killCopies_le_left
    have hF_le : F.edgeSet.ncard ≤ SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) := by
      have h1 := SimpleGraph.card_edgeFinset_le_extremalNumber hfree
      rw [SimpleGraph.edgeFinset, Set.toFinset_card, Fintype.card_fin] at h1
      rw [← Nat.card_coe_set_eq, @Nat.card_eq_fintype_card _ F.fintypeEdgeSet]
      exact h1
    have hG_ncard : G.edgeSet.ncard = G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
    have hG_le : G.edgeSet.ncard ≤ F.edgeSet.ncard + G.copyCount (SimpleGraph.cycleGraph 4) := by
      have h1 := SimpleGraph.le_card_edgeFinset_killCopies_add_copyCount (G := G)
        (H := SimpleGraph.cycleGraph 4)
      simp_rw [SimpleGraph.edgeFinset, Set.toFinset_card, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq] at h1
      exact h1
    have hF_eq_ncard : F.edgeSet.ncard =
        SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph 4) := by
      omega
    have hex_edge : ∃ u v : Fin n, G.Adj u v ∧ ¬ F.Adj u v := by
      by_contra hnone
      push Not at hnone
      have hGF : G ≤ F := fun u v huv => hnone u v huv
      have hEq : G = F := le_antisymm hGF hle
      have hcard_eq : G.edgeSet.ncard = F.edgeSet.ncard := by rw [hEq]
      rw [hG_ncard, hF_eq_ncard] at hcard_eq
      omega
    obtain ⟨u, v, huv, hnotadj⟩ := hex_edge
    have hp_card := hn F hfree
      (by simp only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card']; exact hF_eq_ncard)
      u v (G.ne_of_adj huv) hnotadj
    let P : Finset (Fin n × Fin n) := Finset.univ.filter
      fun p : Fin n × Fin n => F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v
    let Cs : Finset G.Subgraph :=
      (Set.toFinite { H' : G.Subgraph | Nonempty (H'.coe ≃g SimpleGraph.cycleGraph 4) }).toFinset
    have hN : { H' : G.Subgraph | Nonempty (H'.coe ≃g SimpleGraph.cycleGraph 4) }.ncard =
        Cs.card := by
      rw [Set.ncard_eq_toFinset_card _ _]
    have hmap : ∀ p : Fin n × Fin n, F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v →
        ∀ a b : Fin 4, (SimpleGraph.cycleGraph 4).Adj a b →
          G.Adj (![u, p.1, p.2, v] a) (![u, p.1, p.2, v] b) := by
      intro p hp a b hab
      rw [SimpleGraph.cycleGraph_adj] at hab
      fin_cases a <;> fin_cases b <;>
        first
        | exact absurd hab (by decide)
        | exact hle hp.1
        | exact (hle hp.1).symm
        | exact hle hp.2.1
        | exact (hle hp.2.1).symm
        | exact hle hp.2.2
        | exact (hle hp.2.2).symm
        | exact huv
        | exact huv.symm
    have hinj : ∀ p : Fin n × Fin n, F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v →
        Function.Injective ![u, p.1, p.2, v] := by
      intro p hp a b hab
      have hup1 : u ≠ p.1 := F.ne_of_adj hp.1
      have hp12 : p.1 ≠ p.2 := F.ne_of_adj hp.2.1
      have hp2v : p.2 ≠ v := F.ne_of_adj hp.2.2
      have huv' : u ≠ v := G.ne_of_adj huv
      have hup2 : u ≠ p.2 := fun h => hnotadj (h ▸ hp.2.2)
      have hp1v : p.1 ≠ v := fun h => hnotadj (h ▸ hp.1)
      fin_cases a <;> fin_cases b <;>
        first
        | rfl
        | exact absurd hab hup1
        | exact absurd hab hup2
        | exact absurd hab huv'
        | exact absurd hab hp12
        | exact absurd hab hp1v
        | exact absurd hab hp2v
        | exact absurd hab.symm hup1
        | exact absurd hab.symm hup2
        | exact absurd hab.symm huv'
        | exact absurd hab.symm hp12
        | exact absurd hab.symm hp1v
        | exact absurd hab.symm hp2v
    let φ : Fin n × Fin n → G.Subgraph := fun p =>
      if hp : F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v then
        SimpleGraph.Copy.toSubgraph
          { toHom := ⟨![u, p.1, p.2, v], @hmap p hp⟩
            injective' := hinj p hp }
      else ⊥
    have hP_sub : P.card ≤ Cs.card := by
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro p hpP
        have hp : F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v :=
          (Finset.mem_filter.mp hpP).2
        dsimp only [φ, Cs]
        rw [Finset.mem_coe, dif_pos hp, Set.Finite.mem_toFinset]
        exact ⟨(SimpleGraph.Copy.isoToSubgraph _).symm⟩
      · intro p hpP q hqP hpq
        have hp : F.Adj u p.1 ∧ F.Adj p.1 p.2 ∧ F.Adj p.2 v :=
          (Finset.mem_filter.mp hpP).2
        have hq : F.Adj u q.1 ∧ F.Adj q.1 q.2 ∧ F.Adj q.2 v :=
          (Finset.mem_filter.mp hqP).2
        have hup1 : u ≠ p.1 := F.ne_of_adj hp.1
        have huv' : u ≠ v := G.ne_of_adj huv
        have hup2 : u ≠ p.2 := fun h => hnotadj (h ▸ hp.2.2)
        have hp1v : p.1 ≠ v := fun h => hnotadj (h ▸ hp.1)
        have hp2v : p.2 ≠ v := F.ne_of_adj hp.2.2
        have hq1v : q.1 ≠ v := fun h => hnotadj (h ▸ hq.1)
        have huq2 : u ≠ q.2 := fun h => hnotadj (h ▸ hq.2.2)
        have hadj_q1 : (φ p).Adj u q.1 := by
          rw [hpq]
          dsimp only [φ]
          rw [dif_pos hq, SimpleGraph.Subgraph.map_adj]
          exact ⟨0, 1, SimpleGraph.cycleGraph_adj.mpr (by decide), rfl, rfl⟩
        have hadj_q2 : (φ p).Adj v q.2 := by
          rw [hpq]
          dsimp only [φ]
          rw [dif_pos hq, SimpleGraph.Subgraph.map_adj]
          exact ⟨3, 2, SimpleGraph.cycleGraph_adj.mpr (by decide), rfl, rfl⟩
        dsimp only [φ] at hadj_q1 hadj_q2
        rw [dif_pos hp, SimpleGraph.Subgraph.map_adj] at hadj_q1 hadj_q2
        have h1 : p.1 = q.1 := by
          obtain ⟨a, b, hab, ha, hb⟩ := hadj_q1
          have ha0 : a = 0 := by
            fin_cases a
            · rfl
            · exact absurd ha.symm hup1
            · exact absurd ha.symm hup2
            · exact absurd ha.symm huv'
          subst ha0
          rw [SimpleGraph.Subgraph.top_adj, SimpleGraph.cycleGraph_adj] at hab
          fin_cases b
          · exact absurd hab (by decide)
          · exact hb
          · exact absurd hab (by decide)
          · exact absurd hb.symm hq1v
        have h2 : p.2 = q.2 := by
          obtain ⟨a, b, hab, ha, hb⟩ := hadj_q2
          have ha3 : a = 3 := by
            fin_cases a
            · exact absurd ha huv'
            · exact absurd ha hp1v
            · exact absurd ha hp2v
            · rfl
          subst ha3
          rw [SimpleGraph.Subgraph.top_adj, SimpleGraph.cycleGraph_adj] at hab
          fin_cases b
          · exact absurd hb huq2
          · exact absurd hab (by decide)
          · exact hb
          · exact absurd hab (by decide)
        exact Prod.ext h1 h2
    have h2' : 2 ≤ { H' : G.Subgraph | Nonempty (H'.coe ≃g SimpleGraph.cycleGraph 4) }.ncard := by
      rw [hN]
      exact hp_card.trans hP_sub
    exact h2 h2'

end bridge

section structural

open SimpleGraph Matrix

theorem not_sq_two_pow_add_one (k : ℕ) (hk : 4 ≤ k) (u : ℤ) : u ^ 2 ≠ 2 ^ k + 1 := by
  intro h
  have hwZ : ((u.natAbs : ℕ) : ℤ) ^ 2 = 2 ^ k + 1 := by rw [Int.natAbs_sq]; exact h
  have hw : u.natAbs ^ 2 = 2 ^ k + 1 := by exact_mod_cast hwZ
  set w := u.natAbs
  have h16 : 16 ≤ 2 ^ k := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hw4 : 4 ≤ w := by
    by_contra hlt
    have hlt' : w < 4 := by omega
    interval_cases w <;> omega
  obtain ⟨v, hv⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [hv] at hw
  have hfac : v * (v + 2) = 2 ^ k := by
    have : (v + 1) ^ 2 = v * (v + 2) + 1 := by ring
    omega
  have hd1 : v ∣ 2 ^ k := ⟨v + 2, hfac.symm⟩
  have hd2 : v + 2 ∣ 2 ^ k := ⟨v, by rw [← hfac]; ring⟩
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd1
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd2
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have hlt' : i < 2 := by omega
    interval_cases i <;> simp at hi <;> omega
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hlt' : j < 2 := by omega
    interval_cases j <;> first | (simp at hj; omega) | (simp at hj)
  have h4i : 4 ∣ v := by rw [hi]; exact (Nat.pow_dvd_pow 2 hi2)
  have h4j : 4 ∣ v + 2 := by rw [hj]; exact (Nat.pow_dvd_pow 2 hj2)
  omega

theorem sq_of_sq_eq_mul_pow (d c a : ℤ) (t : ℕ) (hc : c ≠ 0) (ha : 0 < a)
    (h : d ^ 2 = c ^ 2 * a ^ (2 * t + 1)) : ∃ u : ℤ, u ^ 2 = a := by
  have hg : c * a ^ t ≠ 0 := mul_ne_zero hc (pow_ne_zero _ ha.ne')
  have h' : d ^ 2 = a * (c * a ^ t) ^ 2 := by rw [h]; ring
  have hdvd : (c * a ^ t) ^ 2 ∣ d ^ 2 := ⟨a, by rw [h']; ring⟩
  obtain ⟨u, hu⟩ := (Int.pow_dvd_pow_iff two_ne_zero).1 hdvd
  refine ⟨u, ?_⟩
  have h2 : (c * a ^ t) ^ 2 * u ^ 2 = (c * a ^ t) ^ 2 * a := by
    rw [← mul_pow, ← hu, h']; ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hg) h2

theorem row_one {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) (hrow : ∀ i, ∑ j, M i j = 1) (i : V) :
    ∃ j, ∀ k, M i k = if k = j then 1 else 0 := by
  have hex : ∃ j, M i j = 1 := by
    by_contra hne
    simp only [not_exists] at hne
    have hz : ∀ j, M i j = 0 := fun j => (h01 i j).resolve_right (hne j)
    have := hrow i
    simp [hz] at this
  obtain ⟨j, hj⟩ := hex
  refine ⟨j, fun k => ?_⟩
  split_ifs with hk
  · rw [hk, hj]
  · have hsum := hrow i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hj] at hsum
    have hz : ∑ x ∈ Finset.univ.erase j, M i x = 0 := by linarith
    have hnn : ∀ x ∈ Finset.univ.erase j, 0 ≤ M i x := fun x _ => by
      rcases h01 i x with h | h <;> simp [h]
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hz k
      (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩)

theorem partner_eq {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) (hrow : ∀ i, ∑ j, M i j = 1)
    {i j k : V} (hj : M i j = 1) (hk : M i k = 1) : j = k := by
  obtain ⟨a, ha⟩ := row_one M h01 hrow i
  have h1 := ha j
  have h2 := ha k
  rw [hj] at h1
  rw [hk] at h2
  split_ifs at h1 h2 with e1 e2 <;> simp_all

theorem mat_sq_one {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℤ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) (hsym : ∀ i j, M i j = M j i)
    (hrow : ∀ i, ∑ j, M i j = 1) : M * M = 1 := by
  ext i l
  obtain ⟨j, hj⟩ := row_one M h01 hrow i
  have hij : M i j = 1 := by rw [hj]; simp
  have hji : M j i = 1 := by rw [hsym]; exact hij
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [hij, one_mul, Matrix.one_apply]
    by_cases hl : i = l
    · subst hl; rw [if_pos rfl]; exact hji
    · rw [if_neg hl]
      rcases h01 j l with h | h
      · exact h
      · exact absurd (partner_eq M h01 hrow hji h) hl
  · intro b _ hb
    rw [hj b, if_neg hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem sign_conj {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] (M : Matrix V V ℤ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) (hsym : ∀ i j, M i j = M j i)
    (hrow : ∀ i, ∑ j, M i j = 1) (hdiag : ∀ i, M i i = 0) :
    ∃ D : Matrix V V ℤ, D * D = 1 ∧ D * M * D = -M := by
  classical
  refine ⟨Matrix.diagonal (fun i => if ∃ j, M i j = 1 ∧ i < j then 1 else -1), ?_, ?_⟩
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    split_ifs <;> norm_num
  · ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply]
    rcases h01 i j with h | h
    · simp [h]
    · have hij : i ≠ j := by
        intro e; rw [e, hdiag] at h; exact zero_ne_one h
      have hji : M j i = 1 := by rw [hsym]; exact h
      have e1 : (∃ x, M i x = 1 ∧ i < x) ↔ i < j := by
        constructor
        · rintro ⟨x, hx, hlt⟩
          rw [partner_eq M h01 hrow h hx]; exact hlt
        · intro hlt; exact ⟨j, h, hlt⟩
      have e2 : (∃ x, M j x = 1 ∧ j < x) ↔ j < i := by
        constructor
        · rintro ⟨x, hx, hlt⟩
          rw [partner_eq M h01 hrow hji hx]; exact hlt
        · intro hlt; exact ⟨i, hji, hlt⟩
      rw [h]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : ¬ j < i := not_lt.2 hlt.le
        simp [e1, e2, hlt, this]
      · have : ¬ i < j := not_lt.2 hgt.le
        simp [e1, e2, hgt, this]

theorem det_key {V : Type*} [Fintype V] [DecidableEq V] (B M J : Matrix V V ℤ) (q : ℤ) (m : ℕ)
    (hcard : Fintype.card V = 2 * m) (hB2 : B * B = q • (1 : Matrix V V ℤ) + J - M)
    (hJM : J * M = J) (hBM : B * M = M * B) (hMM : M * M = 1)
    (D : Matrix V V ℤ) (hDD : D * D = 1) (hDMD : D * M * D = -M) (hq : 0 ≤ q) :
    (B * (1 - M) + (1 + M)).det ^ 2 = ((4 : ℤ) ^ m) ^ 2 * (q + 1) ^ m := by
  have c1 : (1 - M) * B = B * (1 - M) := by rw [sub_mul, mul_sub, one_mul, mul_one, hBM]
  have c2 : (1 + M) * B = B * (1 + M) := by rw [add_mul, mul_add, one_mul, mul_one, hBM]
  have e1 : (1 - M) * (1 + M) = 0 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hMM]; abel
  have e2 : (1 + M) * (1 - M) = 0 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hMM]; abel
  have e3 : (1 - M) * (1 - M) = (2 : ℤ) • (1 - M) := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hMM, two_smul]; abel
  have e4 : (1 + M) * (1 + M) = (2 : ℤ) • (1 + M) := by
    rw [add_mul, one_mul, mul_add, mul_one, hMM, two_smul]; abel
  have e5 : J * (1 - M) = 0 := by rw [mul_sub, mul_one, hJM, sub_self]
  have e6 : M * (1 - M) = -(1 - M) := by rw [mul_sub, mul_one, hMM]; abel
  have T1 : B * (1 - M) * (B * (1 - M)) = (2 : ℤ) • (q • (1 - M) + (1 - M)) := by
    calc B * (1 - M) * (B * (1 - M)) = (B * B) * ((1 - M) * (1 - M)) := by
          rw [mul_assoc B (1 - M), ← mul_assoc (1 - M) B, c1, mul_assoc B (1 - M) (1 - M),
            ← mul_assoc B B]
      _ = (q • (1 : Matrix V V ℤ) + J - M) * ((2 : ℤ) • (1 - M)) := by rw [hB2, e3]
      _ = (2 : ℤ) • (q • (1 - M) + (1 - M)) := by
          rw [mul_smul_comm, sub_mul, add_mul, smul_mul_assoc, one_mul, e5, e6]
          congr 1; abel
  have T2 : B * (1 - M) * (1 + M) = 0 := by rw [mul_assoc, e1, mul_zero]
  have T3 : (1 + M) * (B * (1 - M)) = 0 := by
    rw [← mul_assoc, c2, mul_assoc, e2, mul_zero]
  set X := B * (1 - M) + (1 + M) with hXdef
  have hX : X * X = (2 : ℤ) • ((q + 2) • (1 : Matrix V V ℤ) - q • M) := by
    rw [hXdef, add_mul, mul_add (B * (1 - M)), mul_add (1 + M), T1, T2, T3, e4]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.zero_apply,
      smul_eq_mul]
    ring
  set P := (q + 2) • (1 : Matrix V V ℤ) - q • M with hPdef
  set Q := (q + 2) • (1 : Matrix V V ℤ) + q • M with hQdef
  have hPQ : P * Q = (4 * q + 4) • (1 : Matrix V V ℤ) := by
    rw [hPdef, hQdef]
    simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hMM]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hDQ : D * P * D = Q := by
    rw [hPdef, hQdef, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, hDD,
      mul_smul_comm, smul_mul_assoc, hDMD]
    simp
  have hdetD : D.det * D.det = 1 := by rw [← Matrix.det_mul, hDD, Matrix.det_one]
  have hdetQ : Q.det = P.det := by
    rw [← hDQ, Matrix.det_mul, Matrix.det_mul]
    calc D.det * P.det * D.det = P.det * (D.det * D.det) := by ring
      _ = P.det := by rw [hdetD, mul_one]
  have hP2 : P.det ^ 2 = ((4 * q + 4) ^ m) ^ 2 := by
    calc P.det ^ 2 = P.det * Q.det := by rw [hdetQ]; ring
      _ = (P * Q).det := (Matrix.det_mul P Q).symm
      _ = ((4 * q + 4) ^ m) ^ 2 := by
          rw [hPQ, Matrix.det_smul, Matrix.det_one, hcard, mul_one, ← pow_mul, mul_comm m 2]
  have hXdet : X.det ^ 2 = (2 : ℤ) ^ (2 * m) * P.det := by
    rw [sq, ← Matrix.det_mul, hX, Matrix.det_smul, hcard]
  have hPnn : 0 ≤ P.det := by
    have h0 : 0 ≤ X.det ^ 2 := sq_nonneg _
    rw [hXdet] at h0
    exact (mul_nonneg_iff_of_pos_left (by positivity)).1 h0
  have hc : 0 ≤ (4 * q + 4) ^ m := pow_nonneg (by linarith) m
  have hPval : P.det = (4 * q + 4) ^ m := (pow_left_inj₀ hPnn hc two_ne_zero).1 hP2
  rw [hXdet, hPval]
  rw [show (4 * q + 4) = 4 * (q + 1) by ring, mul_pow, pow_mul]
  ring

theorem c4_map_rel' {V : Type*} (G : SimpleGraph V) {v c x c' : V} (h1 : G.Adj v c)
    (h2 : G.Adj c x) (h3 : G.Adj x c') (h4 : G.Adj c' v) :
    ∀ a b : Fin 4, (a - b = 1 ∨ b - a = 1) → G.Adj (![v, c, x, c'] a) (![v, c, x, c'] b) := by
  intro a b
  fin_cases a <;> fin_cases b <;> intro hab <;>
    first
    | exact absurd hab (by decide)
    | exact h1 | exact h2 | exact h3 | exact h4
    | exact h1.symm | exact h2.symm | exact h3.symm | exact h4.symm

theorem c4_inj' {V : Type*} {v c x c' : V} (h1 : v ≠ c) (h2 : v ≠ x) (h3 : v ≠ c') (h4 : c ≠ x)
    (h5 : c ≠ c') (h6 : x ≠ c') : Function.Injective ![v, c, x, c'] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact absurd hab h1 | exact absurd hab h2 | exact absurd hab h3
    | exact absurd hab h4 | exact absurd hab h5 | exact absurd hab h6
    | exact absurd hab.symm h1 | exact absurd hab.symm h2 | exact absurd hab.symm h3
    | exact absurd hab.symm h4 | exact absurd hab.symm h5 | exact absurd hab.symm h6

theorem codeg_le_one {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hC4 : (cycleGraph 4).Free F) {u v : V} (huv : u ≠ v) :
    (F.neighborFinset u ∩ F.neighborFinset v).card ≤ 1 := by
  by_contra h
  have h' : 1 < (F.neighborFinset u ∩ F.neighborFinset v).card := by omega
  obtain ⟨c, hc, c', hc', hne⟩ := Finset.one_lt_card.1 h'
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hc hc'
  exact hC4 ⟨⟨⟨![u, c, v, c'], fun {a b} hab =>
    c4_map_rel' F hc.1 hc.2.symm hc'.2 hc'.1.symm a b (cycleGraph_adj.mp hab)⟩,
    c4_inj' (F.ne_of_adj hc.1) huv (F.ne_of_adj hc'.1) (F.ne_of_adj hc.2).symm hne
      (F.ne_of_adj hc'.2)⟩⟩

theorem adj_sq_apply {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (i j : V) :
    (F.adjMatrix ℤ * F.adjMatrix ℤ) i j =
      ((F.neighborFinset i ∩ F.neighborFinset j).card : ℤ) := by
  rw [Matrix.mul_apply]
  simp only [adjMatrix_apply, boole_mul, ← ite_and]
  rw [Finset.sum_boole]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, mem_neighborFinset]
  exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

theorem adj_row_sum {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (i : V) : ∑ j, F.adjMatrix ℤ i j = (F.degree i : ℤ) := by
  simp only [adjMatrix_apply]
  rw [Finset.sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

theorem core_kill (q t : ℕ) (hcard : q ^ 2 + q + 2 = 2 * (2 * t + 1))
    (hns : ∀ u : ℤ, u ^ 2 ≠ (q : ℤ) + 1)
    (F : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel F.Adj]
    (hC4 : (cycleGraph 4).Free F)
    (hdeg : ∀ v, F.degree v = q ∨ F.degree v = q + 1)
    (hS : ∀ u v, F.degree u = q → F.degree v = q → ¬ F.Adj u v)
    (htri : ∀ u v w, F.degree u = q → F.Adj u v → F.Adj u w → ¬ F.Adj v w) : False := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin (q ^ 2 + q + 2)) (Fin (q ^ 2 + q + 2)) ℤ,
      A = F.adjMatrix ℤ := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Fin (q ^ 2 + q + 2) → ℤ,
      f = fun v => if F.degree v = q then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (q ^ 2 + q + 2)) (Fin (q ^ 2 + q + 2)) ℤ,
      B = A + Matrix.diagonal f := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Matrix (Fin (q ^ 2 + q + 2)) (Fin (q ^ 2 + q + 2)) ℤ,
      J = Matrix.of fun _ _ => 1 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin (q ^ 2 + q + 2)) (Fin (q ^ 2 + q + 2)) ℤ,
      M = (q : ℤ) • (1 : Matrix (Fin (q ^ 2 + q + 2)) (Fin (q ^ 2 + q + 2)) ℤ) + J - B * B :=
    ⟨_, rfl⟩
  have hAapp : ∀ i j, A i j = if F.Adj i j then 1 else 0 := fun i j => by
    rw [hA]; exact adjMatrix_apply _ _ _
  have hfapp : ∀ i, f i = if F.degree i = q then 1 else 0 := fun i => by rw [hf]
  have hfdeg : ∀ i, (F.degree i : ℤ) + f i = q + 1 := by
    intro i
    rw [hfapp]
    rcases hdeg i with h | h
    · rw [if_pos h, h]
    · rw [if_neg (by omega), h]; push_cast; ring
  have hff : ∀ i, f i * f i = f i := by
    intro i; rw [hfapp]; split_ifs <;> norm_num
  have hBapp : ∀ i j, B i j = A i j + if i = j then f i else 0 := fun i j => by
    rw [hB, Matrix.add_apply, Matrix.diagonal_apply]
  have hBsym : ∀ i j, B i j = B j i := by
    intro i j
    rw [hBapp, hBapp, hAapp, hAapp]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
      by_cases ha : F.Adj i j
      · rw [if_pos ha, if_pos ha.symm]
      · rw [if_neg ha, if_neg (fun h' => ha h'.symm)]
  have hBrow : ∀ i, ∑ j, B i j = (q : ℤ) + 1 := by
    intro i
    simp only [hBapp, Finset.sum_add_distrib]
    rw [hA, adj_row_sum F i, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    exact hfdeg i
  have hBB : ∀ i j, (B * B) i j = ((F.neighborFinset i ∩ F.neighborFinset j).card : ℤ) +
      A i j * f j + f i * A i j + (if i = j then f i * f i else 0) := by
    intro i j
    rw [hB, add_mul, mul_add, mul_add]
    simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    rw [hA, adj_sq_apply]
    ring
  have hMapp : ∀ i j, M i j = (if i = j then (q : ℤ) else 0) + 1 - (B * B) i j := by
    intro i j
    rw [hM, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, hJ,
      Matrix.of_apply, smul_eq_mul]
    split_ifs <;> simp
  have hMdiag : ∀ i, M i i = 0 := by
    intro i
    rw [hMapp, hBB, Finset.inter_self, card_neighborFinset_eq_degree, if_pos rfl, if_pos rfl,
      hff, hAapp, if_neg F.irrefl]
    have := hfdeg i
    linarith
  have hM01 : ∀ i j, M i j = 0 ∨ M i j = 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; left; exact hMdiag i
    · rw [hMapp, hBB, if_neg hij, if_neg hij, hAapp]
      have hc := codeg_le_one F hC4 hij
      by_cases hadj : F.Adj i j
      · rw [if_pos hadj]
        by_cases hi : F.degree i = q
        · have hj : F.degree j ≠ q := fun hj => hS i j hi hj hadj
          have hemp : F.neighborFinset i ∩ F.neighborFinset j = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
            exact htri i j w hi hadj hw.1 hw.2
          left
          rw [hemp, hfapp, hfapp, if_pos hi, if_neg hj]
          simp
        · by_cases hj : F.degree j = q
          · have hemp : F.neighborFinset i ∩ F.neighborFinset j = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro w hw
              rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
              exact htri j i w hj hadj.symm hw.2 hw.1
            left
            rw [hemp, hfapp, hfapp, if_neg hi, if_pos hj]
            simp
          · rw [hfapp, hfapp, if_neg hi, if_neg hj]
            interval_cases (F.neighborFinset i ∩ F.neighborFinset j).card <;> simp
      · rw [if_neg hadj]
        interval_cases (F.neighborFinset i ∩ F.neighborFinset j).card <;> simp
  have hBBsym : ∀ i j, (B * B) i j = (B * B) j i := by
    intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hBsym i x, hBsym x j]; ring
  have hMsym : ∀ i j, M i j = M j i := by
    intro i j
    rw [hMapp, hMapp, hBBsym i j]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  have hsumBB : ∀ i, ∑ j, (B * B) i j = ((q : ℤ) + 1) ^ 2 := by
    intro i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hBrow]
    rw [← Finset.sum_mul, hBrow]
    ring
  have hMrow : ∀ i, ∑ j, M i j = 1 := by
    intro i
    simp only [hMapp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hsumBB]
    ring
  have hJM : J * M = J := by
    ext a b
    rw [Matrix.mul_apply, hJ]
    simp only [Matrix.of_apply, one_mul]
    rw [Finset.sum_congr rfl (fun x _ => hMsym x b), hMrow]
  have hBJ : B * J = J * B := by
    ext a b
    rw [Matrix.mul_apply, Matrix.mul_apply, hJ]
    simp only [Matrix.of_apply, mul_one, one_mul]
    rw [hBrow, Finset.sum_congr rfl (fun x _ => hBsym x b), hBrow]
  have hBM : B * M = M * B := by
    have e1 : B * M = (q : ℤ) • B + B * J - B * B * B := by
      rw [hM, mul_sub, mul_add, mul_smul_comm, mul_one, mul_assoc]
    have e2 : M * B = (q : ℤ) • B + J * B - B * B * B := by
      rw [hM, sub_mul, add_mul, smul_mul_assoc, one_mul]
    rw [e1, e2, hBJ]
  have hB2 : B * B =
      (q : ℤ) • (1 : Matrix (Fin (q ^ 2 + q + 2)) (Fin (q ^ 2 + q + 2)) ℤ) + J - M := by
    rw [hM, sub_sub_cancel]
  have hMM := mat_sq_one M hM01 hMsym hMrow
  obtain ⟨D, hDD, hDMD⟩ := sign_conj M hM01 hMsym hMrow hMdiag
  have hcard' : Fintype.card (Fin (q ^ 2 + q + 2)) = 2 * (2 * t + 1) := by
    rw [Fintype.card_fin, hcard]
  have hkey := det_key B M J (q : ℤ) (2 * t + 1) hcard' hB2 hJM hBM hMM D hDD hDMD
    (by positivity)
  obtain ⟨u, hu⟩ := sq_of_sq_eq_mul_pow _ _ _ t (by positivity) (by positivity) hkey
  exact hns u hu

/-- No `C₄`-free graph on `q² + q + 2` vertices (`q = 2^k`, `k ≥ 4`) has all degrees in
`{q, q+1}` with the degree-`q` vertices independent and in no triangle. -/
theorem direct_parity_kill (k : ℕ) (hk : 4 ≤ k)
    (F : SimpleGraph (Fin ((2 ^ k) ^ 2 + 2 ^ k + 2))) [DecidableRel F.Adj]
    (hC4 : (cycleGraph 4).Free F)
    (hdeg : ∀ v, F.degree v = 2 ^ k ∨ F.degree v = 2 ^ k + 1)
    (hS : ∀ u v, F.degree u = 2 ^ k → F.degree v = 2 ^ k → ¬ F.Adj u v)
    (htri : ∀ u v w, F.degree u = 2 ^ k → F.Adj u v → F.Adj u w → ¬ F.Adj v w) : False := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  refine core_kill (2 ^ (j + 2)) (4 * (2 ^ j) ^ 2 + 2 ^ j) (by rw [pow_add]; ring)
    (fun u hu => not_sq_two_pow_add_one (j + 2) hk u (by rw [hu]; push_cast; ring))
    F hC4 hdeg hS htri

/-- Reiman pair count: in a `C₄`-free graph, if every vertex of `Z` has at least `τ`
neighbours in `B`, then `|Z| τ (τ - 1) ≤ |B| (|B| - 1)`. -/
theorem reiman_count {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hC4 : (cycleGraph 4).Free F) (B Z : Finset V) (τ : ℕ)
    (hZ : ∀ u ∈ Z, τ ≤ (F.neighborFinset u ∩ B).card) :
    Z.card * (τ * (τ - 1)) ≤ B.card * (B.card - 1) := by
  have h1 : Z.card * (τ * (τ - 1)) ≤ ∑ u ∈ Z, (F.neighborFinset u ∩ B).offDiag.card := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]
    exact Nat.mul_le_mul (hZ u hu) (Nat.sub_le_sub_right (hZ u hu) 1)
  have h2 : ∑ u ∈ Z, (F.neighborFinset u ∩ B).offDiag.card ≤ B.offDiag.card := by
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag] at hp
      rw [Finset.mem_coe, Finset.mem_offDiag]
      exact ⟨(Finset.mem_inter.1 hp.2.1).2, (Finset.mem_inter.1 hp.2.2.1).2, hp.2.2.2⟩
    · rintro ⟨u, b, b'⟩ hp ⟨u', c, c'⟩ hp' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_offDiag] at hp hp'
      obtain ⟨-, hb, hb', hne⟩ := hp
      obtain ⟨-, hc, hc', -⟩ := hp'
      have hub : F.Adj u b := (mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hb).1
      have hub' : F.Adj u b' := (mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hb').1
      have hcb : F.Adj u' b := (mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hc).1
      have hcb' : F.Adj u' b' := (mem_neighborFinset _ _ _).1 (Finset.mem_inter.1 hc').1
      have huu : u = u' := by
        by_contra huu
        have hlt : 1 < (F.neighborFinset b ∩ F.neighborFinset b').card := by
          refine Finset.one_lt_card.2 ⟨u, ?_, u', ?_, huu⟩
          · rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
            exact ⟨hub.symm, hub'.symm⟩
          · rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
            exact ⟨hcb.symm, hcb'.symm⟩
        have := codeg_le_one F hC4 (show b ≠ b' from hne)
        omega
      subst huu
      rfl
  rw [Finset.offDiag_card, ← Nat.mul_sub_one] at h2
  exact h1.trans h2

/-- Weighted double count: if every `v ∈ B` sees neighbour-weight at least `W`, then
`|B| W ≤ τ ∑ w + ∑_{u : |N(u) ∩ B| ≥ τ} w(u) |N(u) ∩ B|`. -/
theorem hub_pigeonhole {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (B : Finset V) (w : V → ℕ) (W τ : ℕ)
    (hW : ∀ v ∈ B, W ≤ ∑ u ∈ F.neighborFinset v, w u) :
    B.card * W ≤ τ * ∑ u, w u +
      ∑ u ∈ Finset.univ.filter (fun u => τ ≤ (F.neighborFinset u ∩ B).card),
        w u * (F.neighborFinset u ∩ B).card := by
  classical
  have h1 : B.card * W ≤ ∑ v ∈ B, ∑ u ∈ F.neighborFinset v, w u := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hW
  have h2 : ∑ v ∈ B, ∑ u ∈ F.neighborFinset v, w u =
      ∑ u, w u * (F.neighborFinset u ∩ B).card := by
    have e : ∀ v, ∑ u ∈ F.neighborFinset v, w u = ∑ u, if F.Adj v u then w u else 0 := by
      intro v
      rw [neighborFinset_eq_filter, Finset.sum_filter]
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    congr 2
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, mem_neighborFinset]
    exact ⟨fun h => ⟨h.2.symm, h.1⟩, fun h => ⟨h.2, h.1.symm⟩⟩
  have h3 : ∑ u, w u * (F.neighborFinset u ∩ B).card ≤ τ * ∑ u, w u +
      ∑ u ∈ Finset.univ.filter (fun u => τ ≤ (F.neighborFinset u ∩ B).card),
        w u * (F.neighborFinset u ∩ B).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun u => τ ≤ (F.neighborFinset u ∩ B).card), add_comm]
    refine Nat.add_le_add_right ?_ _
    calc ∑ u ∈ Finset.univ.filter (fun u => ¬ τ ≤ (F.neighborFinset u ∩ B).card),
          w u * (F.neighborFinset u ∩ B).card
        ≤ ∑ u ∈ Finset.univ.filter (fun u => ¬ τ ≤ (F.neighborFinset u ∩ B).card), w u * τ := by
          refine Finset.sum_le_sum fun u hu => ?_
          rw [Finset.mem_filter] at hu
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ ∑ u, w u * τ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = τ * ∑ u, w u := by rw [← Finset.sum_mul, mul_comm]
  rw [h2] at h1
  exact h1.trans h3

/-- Hub forcing (quantitative, `C₄`-free): if every `v ∈ B` has neighbour-weight at least `W`
and `τ ∑ w < |B| W`, then some vertex `z` with at least `τ` neighbours in `B` satisfies
`(|B| W - τ ∑ w) τ (τ - 1) ≤ |B| (|B| - 1) w(z) |N(z) ∩ B|`. -/
theorem hub_forcing_dichotomy {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hC4 : (cycleGraph 4).Free F) (B : Finset V) (w : V → ℕ) (W τ : ℕ)
    (hW : ∀ v ∈ B, W ≤ ∑ u ∈ F.neighborFinset v, w u) (hbig : τ * ∑ u, w u < B.card * W) :
    ∃ z, τ ≤ (F.neighborFinset z ∩ B).card ∧
      (B.card * W - τ * ∑ u, w u) * (τ * (τ - 1)) ≤
        B.card * (B.card - 1) * (w z * (F.neighborFinset z ∩ B).card) := by
  classical
  set Zb := Finset.univ.filter (fun u => τ ≤ (F.neighborFinset u ∩ B).card) with hZb
  have hpig := hub_pigeonhole F B w W τ hW
  rw [← hZb] at hpig
  have hne : Zb.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at hpig
    omega
  obtain ⟨z, hz, hmax⟩ := Finset.exists_max_image Zb
    (fun u => w u * (F.neighborFinset u ∩ B).card) hne
  refine ⟨z, (Finset.mem_filter.1 hz).2, ?_⟩
  have hsum : ∑ u ∈ Zb, w u * (F.neighborFinset u ∩ B).card ≤
      Zb.card * (w z * (F.neighborFinset z ∩ B).card) := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hmax
  have hrei := reiman_count F hC4 B Zb τ (fun u hu => (Finset.mem_filter.1 hu).2)
  have hlow : B.card * W - τ * ∑ u, w u ≤ Zb.card * (w z * (F.neighborFinset z ∩ B).card) := by
    omega
  calc (B.card * W - τ * ∑ u, w u) * (τ * (τ - 1))
      ≤ Zb.card * (w z * (F.neighborFinset z ∩ B).card) * (τ * (τ - 1)) :=
        Nat.mul_le_mul_right _ hlow
    _ = Zb.card * (τ * (τ - 1)) * (w z * (F.neighborFinset z ∩ B).card) := by ring
    _ ≤ B.card * (B.card - 1) * (w z * (F.neighborFinset z ∩ B).card) :=
        Nat.mul_le_mul_right _ hrei

/-- Per-vertex weight bound on `q² + q + 2` vertices: if `v` has degree `q + 1`, is not adjacent
to `l`, and all but at most `η` neighbours of `v` lie in `P_l` (vertices `≠ l`, non-adjacent to
`l`, with no common neighbour with `l`), then `∑_{u ∈ N(v)} (q + 1 - d(u)) ≥ d(l) - (η + 1)`. -/
theorem pl_weight (q : ℕ) (F : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel F.Adj]
    (hC4 : (cycleGraph 4).Free F) (l v : Fin (q ^ 2 + q + 2)) (η : ℕ)
    (hv : F.degree v = q + 1) (hlv : ¬ F.Adj l v)
    (hPv : (F.neighborFinset v \ Finset.univ.filter (fun w => w ≠ l ∧ ¬ F.Adj l w ∧
      (F.neighborFinset l ∩ F.neighborFinset w).card = 0)).card ≤ η) :
    F.degree l - (η + 1) ≤ ∑ u ∈ F.neighborFinset v, (q + 1 - F.degree u) := by
  classical
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin (q ^ 2 + q + 2)), P = Finset.univ.filter (fun w => w ≠ l ∧
      ¬ F.Adj l w ∧ (F.neighborFinset l ∩ F.neighborFinset w).card = 0) := ⟨_, rfl⟩
  rw [← hP] at hPv
  obtain ⟨X, hX⟩ : ∃ X : Finset (Fin (q ^ 2 + q + 2)), X = (F.neighborFinset l).filter
      (fun x => (F.neighborFinset v ∩ F.neighborFinset x).card = 0) := ⟨_, rfl⟩
  have hNX : (F.neighborFinset l).card ≤ X.card + η := by
    have hsub : (F.neighborFinset l).filter
        (fun x => ¬ (F.neighborFinset v ∩ F.neighborFinset x).card = 0) ⊆
        (F.neighborFinset v \ P).biUnion (fun u => F.neighborFinset u ∩ F.neighborFinset l) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨hxl, hc⟩ := hx
      obtain ⟨u, hu⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hc)
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hu
      rw [mem_neighborFinset] at hxl
      rw [Finset.mem_biUnion]
      refine ⟨u, ?_, ?_⟩
      · rw [Finset.mem_sdiff, mem_neighborFinset]
        refine ⟨hu.1, fun huP => ?_⟩
        rw [hP, Finset.mem_filter] at huP
        have hpos : 0 < (F.neighborFinset l ∩ F.neighborFinset u).card := by
          refine Finset.card_pos.2 ⟨x, ?_⟩
          rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
          exact ⟨hxl, hu.2.symm⟩
        omega
      · rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
        exact ⟨hu.2.symm, hxl⟩
    have hcardU : ((F.neighborFinset v \ P).biUnion
        (fun u => F.neighborFinset u ∩ F.neighborFinset l)).card ≤ η := by
      calc _ ≤ ∑ u ∈ F.neighborFinset v \ P, (F.neighborFinset u ∩ F.neighborFinset l).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ u ∈ F.neighborFinset v \ P, 1 := by
            refine Finset.sum_le_sum fun u hu => ?_
            rw [Finset.mem_sdiff, mem_neighborFinset] at hu
            refine codeg_le_one F hC4 ?_
            rintro rfl
            exact hlv hu.1.symm
        _ = (F.neighborFinset v \ P).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ η := hPv
    have hsplit := Finset.card_filter_add_card_filter_not (s := F.neighborFinset l)
      (fun x => (F.neighborFinset v ∩ F.neighborFinset x).card = 0)
    rw [← hX] at hsplit
    have := (Finset.card_le_card hsub).trans hcardU
    omega
  have hXsub : X ⊆ Finset.univ.erase v := by
    intro x hx
    rw [hX, Finset.mem_filter, mem_neighborFinset] at hx
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact hlv hx.1
  have hsumc : ∑ w, (F.neighborFinset v ∩ F.neighborFinset w).card + X.card ≤
      (q + 1) + (q ^ 2 + q + 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), Finset.inter_self,
      card_neighborFinset_eq_degree, hv, ← Finset.sum_sdiff hXsub]
    have hX0 : ∑ w ∈ X, (F.neighborFinset v ∩ F.neighborFinset w).card = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [hX, Finset.mem_filter] at hw
      exact hw.2
    have hrest : ∑ w ∈ Finset.univ.erase v \ X, (F.neighborFinset v ∩ F.neighborFinset w).card ≤
        (Finset.univ.erase v \ X).card := by
      calc _ ≤ ∑ w ∈ Finset.univ.erase v \ X, 1 := by
            refine Finset.sum_le_sum fun w hw => ?_
            rw [Finset.mem_sdiff, Finset.mem_erase] at hw
            exact codeg_le_one F hC4 (Ne.symm hw.1.1)
        _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have hcd : (Finset.univ.erase v \ X).card + X.card = q ^ 2 + q + 1 := by
      rw [Finset.card_sdiff_of_subset hXsub, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_card hXsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at this
      omega
    omega
  have h1 : ∑ w, ((F.neighborFinset v ∩ F.neighborFinset w).card : ℤ) =
      ∑ u ∈ F.neighborFinset v, (F.degree u : ℤ) := by
    have hc : ∀ w, ((F.neighborFinset v ∩ F.neighborFinset w).card : ℤ) =
        ∑ u ∈ F.neighborFinset v, if F.Adj u w then (1 : ℤ) else 0 := fun w => by
      rw [Finset.sum_boole]
      congr 2
      ext u
      simp only [Finset.mem_inter, Finset.mem_filter, mem_neighborFinset]
      exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩
    rw [Finset.sum_congr rfl (fun w _ => hc w), Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_boole, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ u ∈ F.neighborFinset v, (q + 1 - F.degree u) := ⟨_, rfl⟩
  rw [← hS]
  have A1 : ∑ u ∈ F.neighborFinset v, ((q : ℤ) + 1 - F.degree u) ≤ (S : ℤ) := by
    rw [hS, Nat.cast_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    omega
  have A2 : ∑ u ∈ F.neighborFinset v, ((q : ℤ) + 1 - F.degree u) =
      ((q : ℤ) + 1) * (q + 1) - ∑ u ∈ F.neighborFinset v, (F.degree u : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree, hv, nsmul_eq_mul]
    push_cast
    ring
  have A4 : (∑ w, ((F.neighborFinset v ∩ F.neighborFinset w).card : ℤ)) + X.card ≤
      ((q : ℤ) + 1) + ((q : ℤ) ^ 2 + q + 1) := by
    have := hsumc
    rw [← Nat.cast_sum]
    exact_mod_cast this
  have hNXz : ((F.neighborFinset l).card : ℤ) ≤ X.card + η := by exact_mod_cast hNX
  rw [card_neighborFinset_eq_degree] at hNXz
  have hq2 : ((q : ℤ) + 1) * (q + 1) = (q : ℤ) ^ 2 + 2 * q + 1 := by ring
  have hfin : (F.degree l : ℤ) - η - 1 ≤ (S : ℤ) := by linarith
  omega

/-- `P_l` wrapper for hub forcing on `q² + q + 2` vertices. -/
theorem hub_forcing_Pl (q : ℕ) (F : SimpleGraph (Fin (q ^ 2 + q + 2))) [DecidableRel F.Adj]
    (hC4 : (cycleGraph 4).Free F) (l : Fin (q ^ 2 + q + 2)) (η τ : ℕ) (hτ : 2 ≤ τ)
    (B : Finset (Fin (q ^ 2 + q + 2)))
    (hB : ∀ v ∈ B, F.degree v = q + 1 ∧ v ≠ l ∧ ¬ F.Adj l v)
    (hP : ∀ v ∈ B, (F.neighborFinset v \ Finset.univ.filter (fun w => w ≠ l ∧ ¬ F.Adj l w ∧
      (F.neighborFinset l ∩ F.neighborFinset w).card = 0)).card ≤ η) :
    (∀ v ∈ B, F.degree l - (η + 2) ≤ ∑ u ∈ F.neighborFinset v, (q + 1 - F.degree u)) ∧
    (τ * ∑ u, (q + 1 - F.degree u) < B.card * (F.degree l - (η + 2)) →
      ∃ z, z ≠ l ∧ τ ≤ (F.neighborFinset z ∩ B).card ∧
        (B.card * (F.degree l - (η + 2)) - τ * ∑ u, (q + 1 - F.degree u)) * (τ * (τ - 1)) ≤
          B.card * (B.card - 1) * ((q + 1 - F.degree z) * (F.neighborFinset z ∩ B).card)) := by
  have hW : ∀ v ∈ B, F.degree l - (η + 2) ≤ ∑ u ∈ F.neighborFinset v, (q + 1 - F.degree u) := by
    intro v hv
    have := pl_weight q F hC4 l v η (hB v hv).1 (hB v hv).2.2 (hP v hv)
    omega
  refine ⟨hW, fun hbig => ?_⟩
  obtain ⟨z, hz, hbound⟩ := hub_forcing_dichotomy F hC4 B (fun u => q + 1 - F.degree u)
    (F.degree l - (η + 2)) τ hW hbig
  refine ⟨z, ?_, hz, hbound⟩
  rintro rfl
  have hemp : F.neighborFinset z ∩ B = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro v hv
    rw [Finset.mem_inter, mem_neighborFinset] at hv
    exact (hB v hv.2).2.2 hv.1
  rw [hemp, Finset.card_empty] at hz
  omega

end structural

section cyclotomic

open scoped Matrix BigOperators
open Matrix Polynomial

/- Section 1: Parity trace inequality and 2-regular matrix Z -/

private lemma parity_trace_ineq (k : ℕ) (hk : 1 ≤ k)
    (C : Matrix (Fin ((2 ^ k) ^ 2 + 2 ^ k + 3)) (Fin ((2 ^ k) ^ 2 + 2 ^ k + 3)) ℤ)
    (h01 : ∀ i j, C i j = 0 ∨ C i j = 1)
    (hsym : ∀ i j, C i j = C j i)
    (hrow : ∀ i, ∑ j, C i j = (2 ^ k : ℤ) + 1)
    (hcodeg : ∀ i j, i ≠ j → (C * C) i j ≤ 1) :
    let q : ℤ := 2 ^ k
    let N : ℕ := (2 ^ k) ^ 2 + 2 ^ k + 3
    let J : Matrix (Fin N) (Fin N) ℤ := Matrix.of (fun _ _ => 1)
    let Z : Matrix (Fin N) (Fin N) ℤ := q • (1 : Matrix (Fin N) (Fin N) ℤ) + J - C * C
    (∀ i, (C * C) i i = q + 1) ∧
    (∀ i, Z i i = 0) ∧
    (∀ i j, Z i j = 0 ∨ Z i j = 1) ∧
    (∀ i j, Z i j = Z j i) ∧
    (∀ i, ∑ j, Z i j = 2) ∧
    (N : ℤ) ≤ (q + 1) * ∑ i, C i i + ∑ i, (C * Z) i i := by
  intro q N J Z
  have hC_sq_entry : ∀ i j, C i j * C i j = C i j := by
    intro i j
    rcases h01 i j with h | h <;> simp [h]
  have hC_nonneg : ∀ i j, 0 ≤ C i j := by
    intro i j
    rcases h01 i j with h | h <;> omega
  have hC2_diag : ∀ i, (C * C) i i = q + 1 := by
    intro i
    simp only [Matrix.mul_apply]
    calc ∑ j, C i j * C j i = ∑ j, C i j * C i j := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [hsym j i]
      _ = ∑ j, C i j := Finset.sum_congr rfl fun j _ => hC_sq_entry i j
      _ = q + 1 := hrow i
  have hC2_nonneg : ∀ i j, 0 ≤ (C * C) i j := by
    intro i j
    simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hC_nonneg i l) (hC_nonneg l j)
  have hZ_diag : ∀ i, Z i i = 0 := by
    intro i
    simp only [Z, J, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.of_apply, smul_eq_mul, mul_one, hC2_diag i]
    ring
  have hZ_01 : ∀ i j, Z i j = 0 ∨ Z i j = 1 := by
    intro i j
    by_cases hij : i = j
    · subst hij; exact Or.inl (hZ_diag i)
    · have h1 := hcodeg i j hij
      have h2 := hC2_nonneg i j
      have hZij : Z i j = 1 - (C * C) i j := by
        simp only [Z, J, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply_ne hij, Matrix.of_apply, smul_eq_mul, mul_zero, zero_add]
      omega
  have hZ_sym : ∀ i j, Z i j = Z j i := by
    intro i j
    have hC2_sym : (C * C) i j = (C * C) j i := by
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hsym i l, hsym l j, mul_comm]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [Z, J, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, Matrix.one_apply_ne hji, Matrix.of_apply, smul_eq_mul,
        mul_zero, zero_add, hC2_sym]
  have hZ_row : ∀ i, ∑ j, Z i j = 2 := by
    intro i
    have hC2_row : ∑ j, (C * C) i j = (q + 1) ^ 2 := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      calc ∑ l, ∑ j, C i l * C l j = ∑ l, C i l * ∑ j, C l j := by
            refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ l, C i l * (q + 1) := Finset.sum_congr rfl fun l _ => by rw [hrow l]
        _ = (∑ l, C i l) * (q + 1) := (Finset.sum_mul _ _ _).symm
        _ = (q + 1) ^ 2 := by rw [hrow i]; ring
    have hZ_sum : ∑ j, Z i j = q + (N : ℤ) - (q + 1) ^ 2 := by
      have h1 : ∑ j : Fin N, (q • (1 : Matrix (Fin N) (Fin N) ℤ)) i j = q := by
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h2 : ∑ j : Fin N, J i j = (N : ℤ) := by
        simp [J]
      simp only [Z, Matrix.sub_apply, Matrix.add_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, h1, h2]
      rw [hC2_row]
    rw [hZ_sum]
    have hN : (N : ℤ) = q ^ 2 + q + 3 := by
      simp only [N, q]; push_cast; ring
    rw [hN]; ring
  have hZ_nonneg : ∀ i j, 0 ≤ Z i j := by
    intro i j; rcases hZ_01 i j with h | h <;> omega
  have hq_even : 2 ∣ q := by
    have hk' : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rcases hk' with ⟨m, hm⟩
    refine ⟨2 ^ m, ?_⟩
    simp only [q, hm, pow_succ]; ring
  have hCZ_eq : ∀ i, (C * C * C) i i = q * C i i + (q + 1) - (C * Z) i i := by
    intro i
    have hCJ : (C * J) i i = q + 1 := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]
      exact hrow i
    have hC_eq : C * (C * C) = q • C + C * J - C * Z := by
      have hZ_def : C * C = q • (1 : Matrix (Fin N) (Fin N) ℤ) + J - Z := by
        simp only [Z]; abel
      rw [hZ_def, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_assoc, hC_eq]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hCJ]
  have hC3_mod : ∀ i, 2 ∣ ((C * C * C) i i - ∑ j, C i j * C j j) := by
    intro i
    have h_expand : (C * C * C) i i =
        ∑ j, ∑ l, C i j * C j l * C l i := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have h_diag_split : (C * C * C) i i - ∑ j, C i j * C j j =
        ∑ j, ∑ l, if j = l then (0 : ℤ) else C i j * C j l * C l i := by
      rw [h_expand, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : C i j * C j j * C j i = C i j * C j j := by
        rw [hsym j i, mul_right_comm, hC_sq_entry i j]
      have hdiag : ∑ l : Fin N, (if j = l then C i j * C j l * C l i else 0) = C i j * C j j := by
        simp [hterm]
      rw [← hdiag, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [h_diag_split]
    have h_sym_term : ∀ j l : Fin N,
        (if j = l then (0 : ℤ) else C i j * C j l * C l i) =
        (if l = j then (0 : ℤ) else C i l * C l j * C j i) := by
      intro j l
      by_cases hjl : j = l
      · subst hjl; simp
      · have hlj : l ≠ j := Ne.symm hjl
        simp only [hjl, hlj, ↓reduceIte]
        rw [hsym i j, hsym j l, hsym l i]; ring
    set f : Fin N → Fin N → ℤ := fun j l => if j = l then 0 else C i j * C j l * C l i
    have h_lt_gt : ∑ j : Fin N, ∑ l : Fin N, f j l =
        2 * ∑ j : Fin N, ∑ l ∈ Finset.univ.filter (fun l => j < l), f j l := by
      have hsplit : ∀ j : Fin N, ∑ l : Fin N, f j l =
          (∑ l ∈ Finset.univ.filter (fun l => j < l), f j l) +
          (∑ l ∈ Finset.univ.filter (fun l => l < j), f j l) := by
        intro j
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l => j < l)]
        congr 1
        have hsub : Finset.univ.filter (fun l => ¬ j < l) =
            insert j (Finset.univ.filter (fun l => l < j)) := by
          ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          omega
        rw [hsub, Finset.sum_insert (by simp)]
        have hfj : f j j = 0 := by simp [f]
        rw [hfj, zero_add]
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hswap : ∑ j : Fin N, ∑ l ∈ Finset.univ.filter (fun l => l < j), f j l =
          ∑ j : Fin N, ∑ l ∈ Finset.univ.filter (fun l => j < l), f j l := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs
        · exact h_sym_term l j
        · rfl
      rw [hswap]; ring
    rw [h_lt_gt]
    exact dvd_mul_right 2 _
  have h_pt : ∀ i, 1 ≤ (∑ j, C i j * C j j) + (C * Z) i i := by
    intro i
    have h1 : 0 ≤ ∑ j, C i j * C j j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hC_nonneg i j) (hC_nonneg j j)
    have h2 : 0 ≤ (C * Z) i i := by
      simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hC_nonneg i j) (hZ_nonneg j i)
    have hodd : ¬ (2 ∣ ((∑ j, C i j * C j j) + (C * Z) i i)) := by
      intro hdvd
      have h3 := hC3_mod i
      have h4 := hCZ_eq i
      rcases hq_even with ⟨m, hm⟩
      rcases h3 with ⟨a, ha⟩
      rcases hdvd with ⟨b, hb⟩
      rw [hm] at h4
      have : (1 : ℤ) = 2 * (b + a - m * C i i - m) := by linarith
      omega
    by_contra hlt
    push Not at hlt
    have hzero : (∑ j, C i j * C j j) + (C * Z) i i = 0 := by omega
    rw [hzero] at hodd
    exact hodd (dvd_zero 2)
  refine ⟨hC2_diag, hZ_diag, hZ_01, hZ_sym, hZ_row, ?_⟩
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h_pt i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Finset.sum_add_distrib] at hsum
  have hswap : ∑ i : Fin N, ∑ j : Fin N, C i j * C j j = (q + 1) * ∑ j : Fin N, C j j := by
    rw [Finset.sum_comm]
    calc ∑ j, ∑ i, C i j * C j j = ∑ j, (∑ i, C i j) * C j j := by
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ j, (q + 1) * C j j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have : ∑ i, C i j = ∑ i, C j i := Finset.sum_congr rfl fun i _ => hsym i j
          rw [this, hrow j]
      _ = (q + 1) * ∑ j, C j j := (Finset.mul_sum _ _ _).symm
  rw [hswap] at hsum
  exact hsum

/- Section 2: Orienting a 2-regular simple graph into a permutation -/

private lemma orient_two_regular_finset {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) [DecidableRel adj]
    (h_irrefl : ∀ x, ¬ adj x x)
    (h_symm : ∀ x y, adj x y → adj y x) :
    ∀ n : ℕ, ∀ S : Finset α, S.card = n →
    (∀ u ∈ S, (S.filter (adj u)).card = 2) →
    ∃ f : α → α,
      (∀ u ∈ S, f u ∈ S) ∧
      (∀ u ∉ S, f u = u) ∧
      Function.Bijective f ∧
      (∀ u ∈ S, adj u (f u)) ∧
      (∀ u ∈ S, f (f u) ≠ u) ∧
      (∀ u ∈ S, ∀ v ∈ S, adj u v ↔ f u = v ∨ f v = u) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard hdeg
    by_cases hS : S = ∅
    · subst hS
      refine ⟨id, by simp, by simp, Function.bijective_id, by simp, by simp, by simp⟩
    · obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hdeg_v0 : (S.filter (adj v0)).card = 2 := hdeg v0 hv0
      obtain ⟨v1, hv1_mem⟩ : (S.filter (adj v0)).Nonempty :=
        Finset.card_pos.mp (by omega)
      have hv1 : v1 ∈ S := (Finset.mem_filter.mp hv1_mem).1
      have hadj01 : adj v0 v1 := (Finset.mem_filter.mp hv1_mem).2
      have h_other : ∀ x ∈ S, ∀ y ∈ S, adj x y →
          ∃! z, z ∈ S ∧ adj x z ∧ z ≠ y := by
        intro x hx y hy hxy
        have hmem : y ∈ S.filter (adj x) := Finset.mem_filter.mpr ⟨hy, hxy⟩
        have hcard1 : ((S.filter (adj x)).erase y).card = 1 := by
          rw [Finset.card_erase_of_mem hmem, hdeg x hx]
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        refine ⟨z, ?_, ?_⟩
        · have hz_in : z ∈ (S.filter (adj x)).erase y := by rw [hz]; simp
          have h1 := Finset.mem_erase.mp hz_in
          have h2 := Finset.mem_filter.mp h1.2
          exact ⟨h2.1, h2.2, h1.1⟩
        · intro z' ⟨hz'S, hxz', hz'ne⟩
          have hz'_in : z' ∈ (S.filter (adj x)).erase y :=
            Finset.mem_erase.mpr ⟨hz'ne, Finset.mem_filter.mpr ⟨hz'S, hxz'⟩⟩
          rw [hz, Finset.mem_singleton] at hz'_in
          exact hz'_in
      let E : Type _ := {p : α × α // p.1 ∈ S ∧ p.2 ∈ S ∧ adj p.1 p.2}
      have : Finite E := by
        have hsub : Set.Finite {p : α × α | p.1 ∈ S ∧ p.2 ∈ S ∧ adj p.1 p.2} :=
          (S.finite_toSet.prod S.finite_toSet).subset fun p hp => ⟨hp.1, hp.2.1⟩
        exact hsub.to_subtype
      let step : E → E := fun p =>
        let z := Classical.choose (h_other p.1.2 p.2.2.1 p.1.1 p.2.1 (h_symm _ _ p.2.2.2))
        let hz := Classical.choose_spec (h_other p.1.2 p.2.2.1 p.1.1 p.2.1 (h_symm _ _ p.2.2.2))
        ⟨(p.1.2, z), p.2.2.1, hz.1.1, hz.1.2.1⟩
      have hstep_ne : ∀ p : E, (step p).1.2 ≠ p.1.1 := by
        intro p
        exact (Classical.choose_spec (h_other p.1.2 p.2.2.1 p.1.1 p.2.1 (h_symm _ _ p.2.2.2))).1.2.2
      have hstep_inj : Function.Injective step := by
        intro p q hpq
        have h1 : p.1.2 = q.1.2 := congrArg (fun r : E => r.1.1) hpq
        have h2 : (step p).1.2 = (step q).1.2 := congrArg (fun r : E => r.1.2) hpq
        have hp_mem : p.1.1 ∈ S.filter (adj p.1.2) :=
          Finset.mem_filter.mpr ⟨p.2.1, h_symm _ _ p.2.2.2⟩
        have hq_mem : q.1.1 ∈ S.filter (adj p.1.2) :=
          Finset.mem_filter.mpr ⟨q.2.1, h1 ▸ h_symm _ _ q.2.2.2⟩
        have hsp_mem : (step p).1.2 ∈ S.filter (adj p.1.2) :=
          Finset.mem_filter.mpr ⟨(step p).2.2.1, (step p).2.2.2⟩
        have hpair : S.filter (adj p.1.2) = {p.1.1, (step p).1.2} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          · rw [Finset.card_pair (hstep_ne p).symm, hdeg p.1.2 p.2.2.1]
        rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hq_mem
        rcases hq_mem with hqp | hqs
        · exact Subtype.ext (Prod.ext hqp.symm h1)
        · exfalso
          have hnq := hstep_ne q
          rw [← h2] at hnq
          exact hnq hqs.symm
      let p0 : E := ⟨(v0, v1), hv0, hv1, hadj01⟩
      have hex_ret : ∃ L : ℕ, 0 < L ∧ step^[L] p0 = p0 := by
        obtain ⟨a, b, hab, hEq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => step^[m] p0)
        wlog hlt : a < b generalizing a b
        · exact this b a hab.symm hEq.symm (by omega)
        have hdiff : step^[b - a] p0 = p0 := by
          have : step^[a] (step^[b - a] p0) = step^[a] p0 := by
            rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hEq]
          exact hstep_inj.iterate a this
        exact ⟨b - a, by omega, hdiff⟩
      classical
      let L : ℕ := Nat.find hex_ret
      have hL_spec : 0 < L ∧ step^[L] p0 = p0 := Nat.find_spec hex_ret
      have hL_pos : 0 < L := hL_spec.1
      have hL_ret : step^[L] p0 = p0 := hL_spec.2
      have hL_min : ∀ m, 0 < m → m < L → step^[m] p0 ≠ p0 := by
        intro m hm1 hm2
        exact fun h => Nat.find_min hex_ret hm2 ⟨hm1, h⟩
      let w : ℕ → α := fun m => (step^[m] p0).1.1
      have hw_snd : ∀ m, (step^[m] p0).1.2 = w (m + 1) := by
        intro m
        simp only [w, Function.iterate_succ_apply']
        rfl
      have hw_mem : ∀ m, w m ∈ S := fun m => (step^[m] p0).2.1
      have hw_adj : ∀ m, adj (w m) (w (m + 1)) := by
        intro m
        rw [← hw_snd m]
        exact (step^[m] p0).2.2.2
      have hw_ne2 : ∀ m, w (m + 2) ≠ w m := by
        intro m
        have := hstep_ne (step^[m] p0)
        simpa only [w, Function.iterate_succ_apply'] using this
      have hw_per : ∀ m, w (m + L) = w m := by
        intro m
        simp only [w, Function.iterate_add_apply, hL_ret]
      have hw_inj : ∀ i j, i < L → j < L → w i = w j → i = j := by
        intro i j hi hj hij
        by_contra hne
        wlog hlt : i < j generalizing i j
        · exact this j i hj hi hij.symm (Ne.symm hne) (by omega)
        have hstep_rev : ∀ t, w (i + t) = w (j - t) → t < j →
            w (i + t + 1) = w (j - t - 1) ∨ w (i + t + 1) = w (j - t + 1) := by
          intro t ht htj
          have h_nb_eq : S.filter (adj (w (i + t))) = {w (i + t + 1), w (i + t + L - 1)} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨hw_mem _, hw_adj _⟩
              · refine Finset.mem_filter.mpr ⟨hw_mem _, h_symm _ _ ?_⟩
                have hidx : i + t + L - 1 + 1 = i + t + L := by omega
                have h1 := hw_adj (i + t + L - 1)
                rwa [hidx, hw_per] at h1
            · rw [Finset.card_pair, hdeg _ (hw_mem _)]
              intro hEq
              have hidx : i + t + L - 1 + 2 = i + t + 1 + L := by omega
              have h2 := hw_ne2 (i + t + L - 1)
              rw [hidx, hw_per] at h2
              exact h2 hEq
          have hmem1 : w (j - t + 1) ∈ S.filter (adj (w (i + t))) := by
            rw [ht]; exact Finset.mem_filter.mpr ⟨hw_mem _, hw_adj _⟩
          have hmem2 : w (j - t + L - 1) ∈ S.filter (adj (w (i + t))) := by
            rw [ht]
            refine Finset.mem_filter.mpr ⟨hw_mem _, h_symm _ _ ?_⟩
            have hidx : j - t + L - 1 + 1 = j - t + L := by omega
            have h1 := hw_adj (j - t + L - 1)
            rwa [hidx, hw_per] at h1
          have hnb2 : S.filter (adj (w (i + t))) = {w (j - t + 1), w (j - t + L - 1)} := by
            refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
            · intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> assumption
            · rw [Finset.card_pair, hdeg _ (hw_mem _)]
              intro hEq
              have hidx : j - t + L - 1 + 2 = j - t + 1 + L := by omega
              have h2 := hw_ne2 (j - t + L - 1)
              rw [hidx, hw_per] at h2
              exact h2 hEq
          have hin : w (i + t + 1) ∈ ({w (j - t + 1), w (j - t + L - 1)} : Finset α) := by
            rw [← hnb2, h_nb_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hin
          rcases hin with h1 | h2
          · exact Or.inr h1
          · left
            have : j - t + L - 1 = j - t - 1 + L := by omega
            rw [this, hw_per] at h2
            exact h2
        have h_case : w (i + 1) = w (j + 1) ∨ w (i + 1) = w (j - 1) := by
          have h0 := hstep_rev 0 (by simpa using hij) (by omega)
          simp only [add_zero, Nat.sub_zero] at h0
          exact h0.symm
        rcases h_case with hsame | hrev0
        · have hpEq : step^[i] p0 = step^[j] p0 := by
            apply Subtype.ext
            apply Prod.ext hij
            rw [hw_snd i, hw_snd j, hsame]
          have hret' : step^[j - i] p0 = p0 := by
            have : step^[i] (step^[j - i] p0) = step^[i] p0 := by
              rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt), hpEq.symm]
            exact hstep_inj.iterate i this
          exact hL_min (j - i) (by omega) (by omega) hret'
        · have hrev : ∀ t, t ≤ j - i → w (i + t) = w (j - t) := by
            intro t
            induction t using Nat.strong_induction_on with
            | h t iht =>
              intro ht
              rcases t with _ | _ | t
              · simpa using hij
              · simpa using hrev0
              · have ht1 : w (i + (t + 1)) = w (j - (t + 1)) := iht (t + 1) (by omega) (by omega)
                have ht0 : w (i + t) = w (j - t) := iht t (by omega) (by omega)
                have hsplit := hstep_rev (t + 1) ht1 (by omega)
                rcases hsplit with hgood | hbad
                · simpa [Nat.sub_sub, add_assoc] using hgood
                · exfalso
                  have hidx : j - (t + 1) + 1 = j - t := by omega
                  rw [hidx, ← ht0] at hbad
                  have hne2 := hw_ne2 (i + t)
                  have hidx2 : i + (t + 1) + 1 = i + t + 2 := by omega
                  rw [hidx2] at hbad
                  exact hne2 hbad
          set d := j - i
          have hd_pos : 0 < d := by omega
          rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
          · have h1 := hrev (r - 1) (by omega)
            have heq1 : j - (r - 1) = i + (r + 1) := by omega
            rw [heq1] at h1
            have hne2 := hw_ne2 (i + (r - 1))
            have hidx : i + (r - 1) + 2 = i + (r + 1) := by omega
            rw [hidx] at hne2
            exact hne2 h1.symm
          · have h1 := hrev r (by omega)
            have heq : j - r = i + r + 1 := by omega
            rw [heq] at h1
            exact h_irrefl (w (i + r)) (h1 ▸ hw_adj (i + r))
      have hL_ge3 : 3 ≤ L := by
        by_contra hlt3
        have hL12 : L = 1 ∨ L = 2 := by omega
        rcases hL12 with hL1 | hL2
        · have h1 : w 1 = w 0 := by simpa [hL1] using hw_per 0
          exact h_irrefl (w 0) (h1 ▸ hw_adj 0)
        · have h2 : w 2 = w 0 := by simpa [hL2] using hw_per 0
          exact hw_ne2 0 h2
      have hmod_prev : ∀ m, m < L → ((m + L - 1) % L + 1) % L = m := by
        intro m hm
        by_cases hm0 : m = 0
        · subst hm0
          have h1 : (0 + L - 1) % L = L - 1 := by
            rw [zero_add, Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have h1 : (m + L - 1) % L = m - 1 := by
            rw [show m + L - 1 = (m - 1) + L by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hm]
      let C : Finset α := (Finset.range L).image w
      have hC_sub : C ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, _, rfl⟩
        exact hw_mem m
      have hC_nonempty : C.Nonempty := ⟨w 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hL_pos, rfl⟩⟩
      have hC_closed : ∀ u ∈ C, ∀ v ∈ S, adj u v → v ∈ C := by
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
        have hm' : m < L := Finset.mem_range.mp hm
        have hnb : S.filter (adj (w m)) = {w ((m + 1) % L), w ((m + L - 1) % L)} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · refine Finset.mem_filter.mpr ⟨hw_mem _, ?_⟩
              by_cases hml : m + 1 < L
              · rw [Nat.mod_eq_of_lt hml]; exact hw_adj m
              · have hm_eq : m + 1 = L := by omega
                rw [hm_eq, Nat.mod_self]
                have h1 := hw_adj m
                rwa [hm_eq, show L = 0 + L by omega, hw_per 0] at h1
            · refine Finset.mem_filter.mpr ⟨hw_mem _, h_symm _ _ ?_⟩
              by_cases hm0 : m = 0
              · subst hm0
                rw [zero_add, Nat.mod_eq_of_lt (by omega)]
                have h1 := hw_adj (L - 1)
                have hidx : L - 1 + 1 = 0 + L := by omega
                rwa [hidx, hw_per 0] at h1
              · have h1 : (m + L - 1) % L = m - 1 := by
                  rw [show m + L - 1 = (m - 1) + L by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                rw [h1]
                have h2 := hw_adj (m - 1)
                rwa [show m - 1 + 1 = m by omega] at h2
          · rw [Finset.card_pair, hdeg _ (hw_mem _)]
            intro hEq
            have hidx := hw_inj _ _ (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos) hEq
            by_cases hm0 : m = 0
            · subst hm0
              rw [zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx
              omega
            · by_cases hml : m + 1 < L
              · rw [Nat.mod_eq_of_lt hml, show m + L - 1 = (m - 1) + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx
                omega
              · have hm_eq : m + 1 = L := by omega
                rw [hm_eq, Nat.mod_self, show m + L - 1 = (m - 1) + L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx
                omega
        have hv_mem : v ∈ S.filter (adj (w m)) := Finset.mem_filter.mpr ⟨hv, huv⟩
        rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact Finset.mem_image.mpr ⟨(m + 1) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL_pos), rfl⟩
        · exact Finset.mem_image.mpr ⟨(m + L - 1) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL_pos), rfl⟩
      let S' : Finset α := S \ C
      have hS'_card_lt : S'.card < n := by
        rw [← hScard]
        exact Finset.card_lt_card (Finset.sdiff_ssubset hC_sub hC_nonempty)
      have hS'_deg : ∀ u ∈ S', (S'.filter (adj u)).card = 2 := by
        intro u hu
        have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
        have huC : u ∉ C := (Finset.mem_sdiff.mp hu).2
        have hfilt : S'.filter (adj u) = S.filter (adj u) := by
          ext v
          simp only [Finset.mem_filter, S', Finset.mem_sdiff]
          constructor
          · rintro ⟨⟨hvS, _⟩, huv⟩; exact ⟨hvS, huv⟩
          · rintro ⟨hvS, huv⟩
            refine ⟨⟨hvS, fun hvC => huC (hC_closed v hvC u huS (h_symm _ _ huv))⟩, huv⟩
        rw [hfilt, hdeg u huS]
      obtain ⟨f', hf'_mem, hf'_out, hf'_bij, hf'_adj, hf'_ne2, hf'_iff⟩ :=
        ih S'.card hS'_card_lt S' rfl hS'_deg
      let g : α → α := fun u =>
        if hu : u ∈ C then
          let m := Classical.choose (Finset.mem_image.mp hu)
          w ((m + 1) % L)
        else f' u
      have hg_w : ∀ m, m < L → g (w m) = w ((m + 1) % L) := by
        intro m hm
        have hwmC : w m ∈ C := Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩
        simp only [g, dif_pos hwmC]
        have hspec := Classical.choose_spec (Finset.mem_image.mp hwmC)
        have heq : Classical.choose (Finset.mem_image.mp hwmC) = m :=
          hw_inj _ _ (Finset.mem_range.mp hspec.1) hm hspec.2
        rw [heq]
      have hg_outC : ∀ u ∉ C, g u = f' u := by
        intro u hu; simp only [g, dif_neg hu]
      have hg_memC : ∀ u ∈ C, g u ∈ C := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
        rw [hg_w m (Finset.mem_range.mp hm)]
        exact Finset.mem_image.mpr ⟨(m + 1) % L, Finset.mem_range.mpr (Nat.mod_lt _ hL_pos), rfl⟩
      have hg_memS : ∀ u ∈ S, g u ∈ S := by
        intro u hu
        by_cases huC : u ∈ C
        · exact hC_sub (hg_memC u huC)
        · rw [hg_outC u huC]
          exact Finset.sdiff_subset (hf'_mem u (Finset.mem_sdiff.mpr ⟨hu, huC⟩))
      have hg_outS : ∀ u ∉ S, g u = u := by
        intro u hu
        have huC : u ∉ C := fun h => hu (hC_sub h)
        have huS' : u ∉ S' := fun h => hu (Finset.sdiff_subset h)
        rw [hg_outC u huC, hf'_out u huS']
      have hg_inj : Function.Injective g := by
        intro u v huv
        by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C
        · rcases Finset.mem_image.mp huC with ⟨m1, hm1, rfl⟩
          rcases Finset.mem_image.mp hvC with ⟨m2, hm2, rfl⟩
          have hm1' := Finset.mem_range.mp hm1
          have hm2' := Finset.mem_range.mp hm2
          rw [hg_w m1 hm1', hg_w m2 hm2'] at huv
          have hmod := hw_inj _ _ (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos) huv
          have hmEq : m1 = m2 := by
            by_cases h1 : m1 + 1 < L <;> by_cases h2 : m2 + 1 < L
            · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod; omega
            · rw [Nat.mod_eq_of_lt h1, show m2 + 1 = L by omega, Nat.mod_self] at hmod; omega
            · rw [show m1 + 1 = L by omega, Nat.mod_self, Nat.mod_eq_of_lt h2] at hmod; omega
            · omega
          rw [hmEq]
        · exfalso
          have hgu : g u ∈ C := hg_memC u huC
          rw [huv, hg_outC v hvC] at hgu
          by_cases hvS' : v ∈ S'
          · exact (Finset.mem_sdiff.mp (hf'_mem v hvS')).2 hgu
          · rw [hf'_out v hvS'] at hgu; exact hvC hgu
        · exfalso
          have hgv : g v ∈ C := hg_memC v hvC
          rw [← huv, hg_outC u huC] at hgv
          by_cases huS' : u ∈ S'
          · exact (Finset.mem_sdiff.mp (hf'_mem u huS')).2 hgv
          · rw [hf'_out u huS'] at hgv; exact huC hgv
        · rw [hg_outC u huC, hg_outC v hvC] at huv
          exact hf'_bij.1 huv
      have hg_surj : Function.Surjective g := by
        intro y
        by_cases hyC : y ∈ C
        · rcases Finset.mem_image.mp hyC with ⟨m, hm, rfl⟩
          have hm' := Finset.mem_range.mp hm
          refine ⟨w ((m + L - 1) % L), ?_⟩
          rw [hg_w _ (Nat.mod_lt _ hL_pos), hmod_prev m hm']
        · obtain ⟨x, hx⟩ := hf'_bij.2 y
          have hxC : x ∉ C := by
            intro hxC
            have hxS' : x ∉ S' := fun h => (Finset.mem_sdiff.mp h).2 hxC
            rw [hf'_out x hxS'] at hx
            exact hyC (hx ▸ hxC)
          exact ⟨x, by rw [hg_outC x hxC, hx]⟩
      have hg_adj : ∀ u ∈ S, adj u (g u) := by
        intro u hu
        by_cases huC : u ∈ C
        · rcases Finset.mem_image.mp huC with ⟨m, hm, rfl⟩
          have hm' := Finset.mem_range.mp hm
          rw [hg_w m hm']
          by_cases hml : m + 1 < L
          · rw [Nat.mod_eq_of_lt hml]; exact hw_adj m
          · have hm_eq : m + 1 = L := by omega
            rw [hm_eq, Nat.mod_self]
            have h1 := hw_adj m
            rwa [hm_eq, show L = 0 + L by omega, hw_per 0] at h1
        · rw [hg_outC u huC]
          exact hf'_adj u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)
      have hg_ne2 : ∀ u ∈ S, g (g u) ≠ u := by
        intro u hu
        by_cases huC : u ∈ C
        · rcases Finset.mem_image.mp huC with ⟨m, hm, rfl⟩
          have hm' := Finset.mem_range.mp hm
          rw [hg_w m hm', hg_w _ (Nat.mod_lt _ hL_pos)]
          intro hEq
          have hidx := hw_inj _ _ (Nat.mod_lt _ hL_pos) hm' hEq
          by_cases h1 : m + 1 < L
          · rw [Nat.mod_eq_of_lt h1] at hidx
            by_cases h2 : m + 2 < L
            · rw [show m + 1 + 1 = m + 2 by omega, Nat.mod_eq_of_lt h2] at hidx; omega
            · have : m + 1 + 1 = L := by omega
              rw [this, Nat.mod_self] at hidx; omega
          · have : m + 1 = L := by omega
            rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hidx; omega
        · have hguC : g u ∉ C := by
            rw [hg_outC u huC]
            exact (Finset.mem_sdiff.mp (hf'_mem u (Finset.mem_sdiff.mpr ⟨hu, huC⟩))).2
          rw [hg_outC (g u) hguC, hg_outC u huC]
          exact hf'_ne2 u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)
      have hg_iff : ∀ u ∈ S, ∀ v ∈ S, adj u v ↔ g u = v ∨ g v = u := by
        intro u hu v hv
        constructor
        · intro huv
          by_cases huC : u ∈ C
          · have hvC : v ∈ C := hC_closed u huC v hv huv
            rcases Finset.mem_image.mp huC with ⟨m, hm, rfl⟩
            have hm' := Finset.mem_range.mp hm
            have hnb : S.filter (adj (w m)) = {w ((m + 1) % L), w ((m + L - 1) % L)} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl
                · refine Finset.mem_filter.mpr ⟨hw_mem _, ?_⟩
                  rw [← hg_w m hm']; exact hg_adj _ (hw_mem m)
                · refine Finset.mem_filter.mpr ⟨hw_mem _, h_symm _ _ ?_⟩
                  have hgw : g (w ((m + L - 1) % L)) = w m := by
                    rw [hg_w _ (Nat.mod_lt _ hL_pos), hmod_prev m hm']
                  rw [← hgw]; exact hg_adj _ (hw_mem _)
              · rw [Finset.card_pair, hdeg _ (hw_mem _)]
                intro hEq
                have hidx := hw_inj _ _ (Nat.mod_lt _ hL_pos) (Nat.mod_lt _ hL_pos) hEq
                by_cases hm0 : m = 0
                · subst hm0; rw [zero_add, Nat.mod_eq_of_lt (by omega),
                    Nat.mod_eq_of_lt (by omega)] at hidx; omega
                · by_cases hml : m + 1 < L
                  · rw [Nat.mod_eq_of_lt hml, show m + L - 1 = (m - 1) + L by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hidx; omega
                  · rw [show m + 1 = L by omega, Nat.mod_self,
                      show m + L - 1 = (m - 1) + L by omega, Nat.add_mod_right,
                      Nat.mod_eq_of_lt (by omega)] at hidx; omega
            have hv_mem : v ∈ S.filter (adj (w m)) := Finset.mem_filter.mpr ⟨hv, huv⟩
            rw [hnb, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with rfl | rfl
            · left; exact hg_w m hm'
            · right; rw [hg_w _ (Nat.mod_lt _ hL_pos), hmod_prev m hm']
          · have hvC : v ∉ C := fun h => huC (hC_closed v h u hu (h_symm _ _ huv))
            rw [hg_outC u huC, hg_outC v hvC]
            exact (hf'_iff u (Finset.mem_sdiff.mpr ⟨hu, huC⟩) v
              (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)).mp huv
        · rintro (rfl | rfl)
          · exact hg_adj u hu
          · exact h_symm _ _ (hg_adj v hv)
      exact ⟨g, hg_memS, hg_outS, ⟨hg_inj, hg_surj⟩, hg_adj, hg_ne2, hg_iff⟩

private lemma orient_two_regular {N : ℕ}
    (Z : Matrix (Fin N) (Fin N) ℤ)
    (hZ01 : ∀ i j, Z i j = 0 ∨ Z i j = 1)
    (hZsym : ∀ i j, Z i j = Z j i)
    (hZdiag : ∀ i, Z i i = 0)
    (hZrow : ∀ i, ∑ j, Z i j = 2) :
    ∃ σ : Equiv.Perm (Fin N),
      (∀ i, σ i ≠ i) ∧
      (∀ i, σ (σ i) ≠ i) ∧
      (∀ i j, Z i j = (if σ i = j then 1 else 0) + (if σ⁻¹ i = j then 1 else 0)) := by
  let adj : Fin N → Fin N → Prop := fun i j => Z i j = 1
  let : DecidableRel adj := fun i j => inferInstanceAs (Decidable (Z i j = 1))
  have h_irrefl : ∀ i, ¬ adj i i := fun i h => by
    have := hZdiag i; omega
  have h_symm : ∀ i j, adj i j → adj j i := fun i j h => by
    simp only [adj] at h ⊢; rw [← hZsym]; exact h
  have hdeg : ∀ i ∈ (Finset.univ : Finset (Fin N)), (Finset.univ.filter (adj i)).card = 2 := by
    intro i _
    have hsum : ∑ j : Fin N, Z i j = ((Finset.univ.filter (adj i)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases hZ01 i j with h | h <;> simp [h]
    have h2 := hZrow i
    omega
  obtain ⟨f, _, _, hbij, hadj, hne2, hiff⟩ :=
    orient_two_regular_finset adj h_irrefl h_symm N Finset.univ (by simp) hdeg
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective f hbij
  have hσ_apply : ∀ i, σ i = f i := fun _ => rfl
  have hσ_app_inv : ∀ x, σ (σ⁻¹ x) = x := σ.apply_symm_apply
  have hσ_inv_app : ∀ x, σ⁻¹ (σ x) = x := σ.symm_apply_apply
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro i hi
    have h1 : adj i (σ i) := hadj i (Finset.mem_univ i)
    rw [hi] at h1
    exact h_irrefl i h1
  · intro i hi
    exact hne2 i (Finset.mem_univ i) hi
  · intro i j
    have hneq : σ i ≠ σ⁻¹ i := by
      intro h
      have : σ (σ i) = i := by rw [h, hσ_app_inv]
      exact hne2 i (Finset.mem_univ i) this
    have hiff' : Z i j = 1 ↔ σ i = j ∨ σ⁻¹ i = j := by
      change adj i j ↔ σ i = j ∨ σ⁻¹ i = j
      rw [hiff i (Finset.mem_univ i) j (Finset.mem_univ j)]
      simp only [← hσ_apply]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · right; rw [← h, hσ_inv_app]
      · rintro (h | h)
        · exact Or.inl h
        · right; rw [← h, hσ_app_inv]
    rcases hZ01 i j with h0 | h1
    · have hnot : ¬ (σ i = j ∨ σ⁻¹ i = j) := by
        intro h; have := hiff'.mpr h; omega
      push Not at hnot
      rw [h0, if_neg hnot.1, if_neg hnot.2]; ring
    · have hor := hiff'.mp h1
      rcases hor with rfl | rfl
      · rw [h1, if_pos rfl, if_neg hneq.symm]; ring
      · rw [h1, if_neg hneq, if_pos rfl]; ring

/- Section 3: Cyclotomic Non-Square Lemma -/

private lemma mem_of_mul_mem_prime_sq {K : Type*} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime] (hPne : P ≠ ⊥)
    {a b : NumberField.RingOfIntegers K} (ha : a ∉ P ^ 2) (hab : a * b ∈ P ^ 2) :
    b ∈ P := by
  by_contra hb
  have hPprime : Prime P := Ideal.prime_of_isPrime hPne inferInstance
  have hPb : ¬ P ∣ Ideal.span {b} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hb
  have hP2ab : P ^ 2 ∣ Ideal.span {a} * Ideal.span {b} := by
    rw [Ideal.span_singleton_mul_span_singleton, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem]
    exact hab
  have hPa : P ∣ Ideal.span {a} := by
    have h1 : P ∣ Ideal.span {a} * Ideal.span {b} := dvd_trans (dvd_pow_self P (by decide)) hP2ab
    exact (hPprime.dvd_or_dvd h1).resolve_right hPb
  rcases hPa with ⟨I, hI⟩
  have hP2' : P * P ∣ P * (I * Ideal.span {b}) := by
    rw [← sq, ← mul_assoc, ← hI]; exact hP2ab
  have hPIb : P ∣ I * Ideal.span {b} :=
    (mul_dvd_mul_iff_left hPne).mp hP2'
  have hPI : P ∣ I := (hPprime.dvd_or_dvd hPIb).resolve_right hPb
  have hP2a : P ^ 2 ∣ Ideal.span {a} := by
    rw [hI, sq]; exact mul_dvd_mul_left P hPI
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem] at hP2a
  exact ha hP2a

private lemma two_dvd_norm_of_mem_prime_over_two {K : Type*} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(2 : ℤ)})]
    {x : NumberField.RingOfIntegers K} (hx : x ∈ P) :
    (2 : ℤ) ∣ Algebra.norm ℤ x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : (Ideal.span {(2 : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  have : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (Ideal.span {(2 : ℤ)})
  have hle : Ideal.span {x} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hx
  have h1 : Ideal.absNorm P ∣ Ideal.absNorm (Ideal.span {x}) :=
    Ideal.absNorm_dvd_absNorm_of_le hle
  rw [Ideal.absNorm_span_singleton] at h1
  have h2 : Ideal.absNorm P = 2 ^ P.inertiaDeg ℤ := by
    simpa using (Ideal.pow_inertiaDeg (p := 2) (P := P)).symm
  have hpos : 0 < P.inertiaDeg ℤ := P.inertiaDeg_pos ℤ
  have h2dvd : 2 ∣ Ideal.absNorm P := by
    rw [h2]; exact dvd_pow_self 2 (by omega)
  have h2nat : 2 ∣ (Algebra.norm ℤ x).natAbs := dvd_trans h2dvd h1
  exact Int.ofNat_dvd_left.mpr h2nat

private lemma le_ramificationIdx_of_le_pow {K : Type*} [Field K] [NumberField K]
    (P : Ideal (NumberField.RingOfIntegers K)) [P.IsPrime]
    [P.LiesOver (Ideal.span {(2 : ℤ)})] {n : ℕ}
    (hle : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers K)) (Ideal.span {(2 : ℤ)}) ≤ P ^ n) :
    n ≤ P.ramificationIdx ℤ := by
  have h2bot : (Ideal.span {(2 : ℤ)} : Ideal ℤ) ≠ ⊥ := by simp
  have hmap_ne : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers K)) (Ideal.span {(2 : ℤ)}) ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot h2bot
  have hPne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h2bot P
  have hPprime : Prime P := Ideal.prime_of_isPrime hPne inferInstance
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (Ideal.span {(2 : ℤ)}) P hmap_ne]
  rcases Ideal.dvd_iff_le.mpr hle with ⟨J, hJ⟩
  have hJne : J ≠ ⊥ := by
    intro h; rw [h, Ideal.mul_bot] at hJ; exact hmap_ne hJ
  have hPpow_ne : P ^ n ≠ ⊥ := pow_ne_zero n hPne
  rw [hJ, UniqueFactorizationMonoid.normalizedFactors_mul hPpow_ne hJne,
    Multiset.count_add, UniqueFactorizationMonoid.normalizedFactors_pow, Multiset.count_nsmul,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible,
    normalize_eq, Multiset.count_singleton_self, mul_one]
  omega

private lemma not_sq_mod_four {z : ℤ} (hz : z % 4 = 2) (t : ℤ) (ht : z = t ^ 2) : False := by
  have hmod : (t ^ 2) % 4 = (t % 4) * (t % 4) % 4 := by
    rw [sq, Int.mul_emod]
  have hrange : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hrange with h | h | h | h <;> rw [ht, hmod, h] at hz <;> omega

private lemma cyclotomic_nonsquare_two_pow (k r : ℕ) (hk : 4 ≤ k)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 ^ (r + 3))) (α : ℂ)
    (hα_mem : α ∈ IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ))
    (hα_sq : α ^ 2 = (2 ^ k : ℂ) - (ζ + ζ⁻¹)) : False := by
  let P_int : ℕ → ℤ[X] := Nat.rec X (fun _ p => p.comp (X ^ 2 - C 2))
  have hdeg_C2_lt : (C (2 : ℤ)).degree < (X ^ 2 : ℤ[X]).degree := by
    rw [degree_C (by norm_num), degree_X_pow]; decide
  have hq_monic : (X ^ 2 - C (2 : ℤ)).Monic :=
    (monic_X_pow 2).sub_of_left hdeg_C2_lt
  have hq_deg : (X ^ 2 - C (2 : ℤ)).natDegree = 2 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_C, natDegree_X_pow]; omega
  have hPint_monic : ∀ m, (P_int m).Monic := by
    intro m
    induction m with
    | zero => exact monic_X
    | succ m ih => exact ih.comp hq_monic (by rw [hq_deg]; decide)
  have hPint_deg : ∀ m, (P_int m).natDegree = 2 ^ m := by
    intro m
    induction m with
    | zero => simp [P_int]
    | succ m ih =>
      change ((P_int m).comp (X ^ 2 - C 2)).natDegree = 2 ^ (m + 1)
      rw [Polynomial.natDegree_comp, ih, hq_deg, pow_succ]
  have hPint_mod : ∀ m (z : ℤ), 2 ∣ z → (P_int (m + 1)).eval z % 4 = 2 := by
    intro m
    induction m with
    | zero =>
      intro z ⟨u, hu⟩
      change (P_int 1).eval z % 4 = 2
      have hev : (P_int 1).eval z = z ^ 2 - 2 := by simp [P_int]
      have hsq4 : (2 * u) ^ 2 - 2 = 4 * u ^ 2 - 2 := by ring
      rw [hev, hu, hsq4]; omega
    | succ m ih =>
      intro z ⟨u, hu⟩
      change ((P_int (m + 1)).comp (X ^ 2 - C 2)).eval z % 4 = 2
      rw [eval_comp]
      have hev : (X ^ 2 - C (2 : ℤ)).eval z = z ^ 2 - 2 := by simp
      rw [hev]
      exact ih (z ^ 2 - 2) ⟨2 * u ^ 2 - 1, by rw [hu]; ring⟩
  have hPint_root : ∀ m (η : ℂ), IsPrimitiveRoot η (2 ^ (m + 2)) →
      aeval (η + η⁻¹) (P_int m) = 0 := by
    intro m
    induction m with
    | zero =>
      intro η hη
      have h4 : η ^ 4 = 1 := hη.pow_eq_one
      have h2ne : η ^ 2 ≠ 1 := hη.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
      have h2eq : η ^ 2 = -1 := by
        have hfac : (η ^ 2 - 1) * (η ^ 2 + 1) = 0 := by
          have : (η ^ 2 - 1) * (η ^ 2 + 1) = η ^ 4 - 1 := by ring
          rw [this, h4, sub_self]
        rcases mul_eq_zero.mp hfac with h | h
        · exact absurd (sub_eq_zero.mp h) h2ne
        · exact eq_neg_of_add_eq_zero_left h
      have hη_ne : η ≠ 0 := hη.ne_zero (by norm_num)
      have hsum : η + η⁻¹ = 0 := by
        apply mul_left_cancel₀ hη_ne
        calc η * (η + η⁻¹) = η ^ 2 + η * η⁻¹ := by ring
          _ = -1 + 1 := by rw [h2eq, mul_inv_cancel₀ hη_ne]
          _ = 0 := by ring
          _ = η * 0 := by ring
      simpa [P_int] using hsum
    | succ m ih =>
      intro η hη
      have hη2 : IsPrimitiveRoot (η ^ 2) (2 ^ (m + 2)) := by
        have hmul : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
        exact hη.pow (by positivity) hmul
      have hη_ne : η ≠ 0 := hη.ne_zero (by positivity)
      have hsq : (η + η⁻¹) ^ 2 - 2 = η ^ 2 + (η ^ 2)⁻¹ := by
        rw [← inv_pow]
        have hinv : η * η⁻¹ = 1 := mul_inv_cancel₀ hη_ne
        calc (η + η⁻¹) ^ 2 - 2 = η ^ 2 + 2 * (η * η⁻¹) + (η⁻¹) ^ 2 - 2 := by ring
          _ = η ^ 2 + (η⁻¹) ^ 2 := by rw [hinv]; ring
      change aeval (η + η⁻¹) ((P_int m).comp (X ^ 2 - C 2)) = 0
      rw [aeval_comp]
      have hinner : aeval (η + η⁻¹) (X ^ 2 - C (2 : ℤ)) = η ^ 2 + (η ^ 2)⁻¹ := by
        rw [map_sub, map_pow, aeval_X, aeval_C, eq_intCast, Int.cast_ofNat]
        exact hsq
      rw [hinner]
      exact ih (η ^ 2) hη2
  let lam : ℂ := ζ + ζ⁻¹
  let Kplus : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({lam} : Set ℂ)
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by positivity)
  have hlam_mem_L : lam ∈ L := by
    have hζL : ζ ∈ L := IntermediateField.mem_adjoin_simple_self ℚ ζ
    exact L.add_mem hζL (L.inv_mem hζL)
  have hKplus_le_L : Kplus ≤ L := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Set.mem_singleton_iff] at hx
    rwa [hx]
  have : NeZero (2 ^ (r + 3)) := ⟨by positivity⟩
  have hL_cyc : IsCyclotomicExtension {2 ^ (r + 3)} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ L hζ).mpr rfl
  have hL_finrank : Module.finrank ℚ L = 2 ^ (r + 2) := by
    rw [IsCyclotomicExtension.Rat.finrank (2 ^ (r + 3)) L,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    norm_num
  have hL_fin : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {2 ^ (r + 3)} ℚ L
  let incl : Kplus →ₐ[ℚ] L := IntermediateField.inclusion hKplus_le_L
  have hKplus_fin : FiniteDimensional ℚ Kplus :=
    Module.Finite.of_injective incl.toLinearMap (IntermediateField.inclusion_injective hKplus_le_L)
  let : Algebra Kplus L := incl.toAlgebra
  have : IsScalarTower ℚ Kplus L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let ζL : L := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  let lamK : Kplus := ⟨lam, IntermediateField.mem_adjoin_simple_self ℚ lam⟩
  let Q0 : Kplus[X] := X ^ 2 - C lamK * X + 1
  have hQ0_monic : Q0.Monic := by
    have hd1 : (C lamK * X).degree < (X ^ 2 : Kplus[X]).degree := by
      have h1 : (C lamK * X).degree ≤ 1 := by
        calc (C lamK * X).degree ≤ (C lamK).degree + X.degree := degree_mul_le _ _
          _ ≤ 0 + 1 := add_le_add degree_C_le (le_of_eq degree_X)
          _ = 1 := zero_add 1
      rw [degree_X_pow]
      exact lt_of_le_of_lt h1 (by decide)
    have hsub : (X ^ 2 - C lamK * X).Monic := (monic_X_pow 2).sub_of_left hd1
    have hd2 : (1 : Kplus[X]).degree < (X ^ 2 - C lamK * X).degree := by
      have hdeg2 : (X ^ 2 - C lamK * X).degree = ((2 : ℕ) : WithBot ℕ) := by
        rw [degree_sub_eq_left_of_degree_lt hd1, degree_X_pow]
      rw [hdeg2, degree_one]
      exact WithBot.coe_lt_coe.mpr (by decide)
    exact hsub.add_of_left hd2
  have hQ0_root : aeval ζL Q0 = 0 := by
    apply Subtype.ext
    change L.val (aeval ζL Q0) = 0
    simp only [Q0, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
    change ζ ^ 2 - lam * ζ + 1 = 0
    simp only [lam]
    calc ζ ^ 2 - (ζ + ζ⁻¹) * ζ + 1 = 1 - ζ⁻¹ * ζ := by ring
      _ = 1 - 1 := by rw [inv_mul_cancel₀ hζ_ne]
      _ = 0 := sub_self 1
  have hζ_int_Kplus : IsIntegral Kplus ζL := ⟨Q0, hQ0_monic, hQ0_root⟩
  have hL_over_Kplus : Module.finrank Kplus L ≤ 2 := by
    have htop : IntermediateField.adjoin Kplus ({ζL} : Set L) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx_mem : (x : ℂ) ∈ L := x.2
      let M : IntermediateField ℚ L :=
        IntermediateField.restrictScalars ℚ (IntermediateField.adjoin Kplus ({ζL} : Set L))
      have hsub : L ≤ IntermediateField.map (IntermediateField.val L) M := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        simp only [Set.mem_singleton_iff] at hy
        subst hy
        exact ⟨ζL, IntermediateField.mem_adjoin_simple_self Kplus ζL, rfl⟩
      rcases hsub hx_mem with ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have hfr : Module.finrank Kplus L = (minpoly Kplus ζL).natDegree := by
      rw [← IntermediateField.adjoin.finrank hζ_int_Kplus, htop]
      exact (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm
    rw [hfr]
    have hQ0_ne : Q0 ≠ 0 := hQ0_monic.ne_zero
    have hdvd : minpoly Kplus ζL ∣ Q0 := minpoly.dvd Kplus ζL hQ0_root
    have hdegQ : Q0.natDegree ≤ 2 := by
      calc Q0.natDegree ≤ max (X ^ 2 - C lamK * X).natDegree (1 : Kplus[X]).natDegree :=
            natDegree_add_le _ _
        _ ≤ max (max (X ^ 2 : Kplus[X]).natDegree (C lamK * X).natDegree) 0 := by
            gcongr; exact natDegree_sub_le _ _; simp
        _ ≤ 2 := by
            have h1 : (C lamK * X).natDegree ≤ 1 := by
              calc (C lamK * X).natDegree ≤ (C lamK).natDegree + X.natDegree := natDegree_mul_le
                _ = 1 := by simp
            simp; omega
    exact le_trans (Polynomial.natDegree_le_of_dvd hdvd hQ0_ne) hdegQ
  have hKplus_deg_ge : 2 ^ (r + 1) ≤ Module.finrank ℚ Kplus := by
    have hmul := Module.finrank_mul_finrank ℚ Kplus L
    rw [hL_finrank] at hmul
    have h2 : 2 ^ (r + 2) = 2 ^ (r + 1) * 2 := by ring
    nlinarith only [hmul, hL_over_Kplus, h2]
  let P_rat : ℚ[X] := (P_int (r + 1)).map (algebraMap ℤ ℚ)
  have hPrat_monic : P_rat.Monic := (hPint_monic (r + 1)).map (algebraMap ℤ ℚ)
  have hPrat_deg : P_rat.natDegree = 2 ^ (r + 1) := by
    rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int]
    exact hPint_deg (r + 1)
  have hPrat_root_lam : aeval lam P_rat = 0 := by
    rw [show P_rat = (P_int (r + 1)).map (algebraMap ℤ ℚ) from rfl, aeval_map_algebraMap]
    exact hPint_root (r + 1) ζ hζ
  let qK : Kplus := (2 ^ k : Kplus)
  let xK : Kplus := qK - lamK
  let αK : Kplus := ⟨α, hα_mem⟩
  have hxK_eq : xK = αK ^ 2 := by
    apply Subtype.ext
    change (2 ^ k : ℂ) - lam = α ^ 2
    exact hα_sq.symm
  let Q : ℚ[X] := P_rat.comp (C (2 ^ k : ℚ) - X)
  have hneg_eq : (C (2 ^ k : ℚ) - X : ℚ[X]) = C (2 ^ k : ℚ) + (-X) := by ring
  have hneg_deg : (C (2 ^ k : ℚ) - X : ℚ[X]).natDegree = 1 := by
    rw [hneg_eq, natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · simp
  have hneg_lc : (C (2 ^ k : ℚ) - X : ℚ[X]).leadingCoeff = -1 := by
    rw [hneg_eq, leadingCoeff_add_of_degree_lt]
    · simp
    · calc (C (2 ^ k : ℚ)).degree ≤ 0 := degree_C_le
        _ < 1 := by decide
        _ = (-X : ℚ[X]).degree := by rw [degree_neg, degree_X]
  have hQ_monic : Q.Monic := by
    show Q.leadingCoeff = 1
    rw [Polynomial.leadingCoeff_comp (by rw [hneg_deg]; omega), hPrat_monic.leadingCoeff,
      hneg_lc, hPrat_deg, one_mul]
    have heven : Even (2 ^ (r + 1)) := ⟨2 ^ r, by ring⟩
    exact heven.neg_one_pow
  have hQ_deg : Q.natDegree = 2 ^ (r + 1) := by
    rw [Polynomial.natDegree_comp, hPrat_deg, hneg_deg, mul_one]
  have hQ_root : aeval xK Q = 0 := by
    apply Subtype.ext
    have h1 : (aeval xK Q : ℂ) = aeval (xK : ℂ) Q :=
      (Polynomial.aeval_algHom_apply (IntermediateField.val Kplus) xK Q).symm
    rw [h1, ZeroMemClass.coe_zero]
    change aeval ((2 ^ k : ℂ) - lam) (P_rat.comp (C (2 ^ k : ℚ) - X)) = 0
    rw [aeval_comp]
    have hinner : aeval ((2 ^ k : ℂ) - lam) (C (2 ^ k : ℚ) - X) = lam := by
      simp
    rw [hinner]
    exact hPrat_root_lam
  have hQ_c0 : Q.coeff 0 = P_rat.eval (2 ^ k : ℚ) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, show Q = P_rat.comp (C (2 ^ k : ℚ) - X) from rfl,
      Polynomial.eval_comp]
    simp
  have hxK_top : IntermediateField.adjoin ℚ ({xK} : Set Kplus) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy_mem : (y : ℂ) ∈ Kplus := y.2
    have hsub : Kplus ≤ IntermediateField.map (IntermediateField.val Kplus)
        (IntermediateField.adjoin ℚ ({xK} : Set Kplus)) := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      refine ⟨qK - xK, ?_, ?_⟩
      · refine Subalgebra.sub_mem _ ?_ (IntermediateField.mem_adjoin_simple_self ℚ xK)
        have : qK = algebraMap ℚ Kplus (2 ^ k : ℚ) := by
          apply Subtype.ext; simp [qK]
        rw [this]
        exact IntermediateField.algebraMap_mem _ _
      · change (qK - xK : ℂ) = lam
        simp [xK, qK, lamK]
    rcases hsub hy_mem with ⟨w, hw, hwy⟩
    have : w = y := Subtype.ext hwy
    rwa [← this]
  have hxK_int : IsIntegral ℚ xK := ⟨Q, hQ_monic, hQ_root⟩
  have hmin_xK : minpoly ℚ xK = Q := by
    have hdvd : minpoly ℚ xK ∣ Q := minpoly.dvd ℚ xK hQ_root
    have hdeg_eq : (minpoly ℚ xK).natDegree = Module.finrank ℚ Kplus := by
      rw [← IntermediateField.adjoin.finrank hxK_int, hxK_top]
      exact LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv
    have hdeg_le : Q.natDegree ≤ (minpoly ℚ xK).natDegree := by
      rw [hQ_deg, hdeg_eq]; exact hKplus_deg_ge
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxK_int) hQ_monic
      hdvd hdeg_le).symm
  have hnorm_xK : Algebra.norm ℚ xK = P_rat.eval (2 ^ k : ℚ) := by
    have hpb_top : Algebra.adjoin ℚ ({xK} : Set Kplus) = ⊤ := by
      have h1 := IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hxK_int.isAlgebraic
      rw [← h1, hxK_top]
      rfl
    let pb : PowerBasis ℚ Kplus := PowerBasis.ofAdjoinEqTop' hxK_int hpb_top
    have hgen : pb.gen = xK := by simp [pb]
    have hnorm := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly pb
    rw [← pb.natDegree_minpoly, hgen, hmin_xK, hQ_deg, hQ_c0] at hnorm
    have heven : Even (2 ^ (r + 1)) := ⟨2 ^ r, by ring⟩
    rw [heven.neg_one_pow, one_mul] at hnorm
    exact hnorm
  have hαK_int : IsIntegral ℤ αK := by
    have hlam_intZ : IsIntegral ℤ lamK := by
      refine ⟨P_int (r + 1), hPint_monic (r + 1), ?_⟩
      apply Subtype.ext
      rw [← aeval_def]
      have h1 : (aeval lamK (P_int (r + 1)) : ℂ) = aeval (lamK : ℂ) (P_int (r + 1)) :=
        (Polynomial.aeval_algHom_apply
          (IntermediateField.val Kplus).toRingHom.toIntAlgHom lamK (P_int (r + 1))).symm
      rw [h1, ZeroMemClass.coe_zero]
      exact hPint_root (r + 1) ζ hζ
    have hqK_intZ : IsIntegral ℤ qK := by
      have h1 : qK = algebraMap ℤ Kplus (2 ^ k : ℤ) := by
        apply Subtype.ext; simp [qK]
      rw [h1]
      exact isIntegral_algebraMap
    have hx_intZ : IsIntegral ℤ xK := hqK_intZ.sub hlam_intZ
    exact IsIntegral.of_pow (by decide : 0 < 2) (hxK_eq ▸ hx_intZ)
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ αK) := Algebra.isIntegral_norm ℚ hαK_int
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hsq_rat : P_rat.eval (2 ^ k : ℚ) = (t : ℚ) ^ 2 := by
    rw [← hnorm_xK, hxK_eq, map_pow, ← ht]
    rfl
  have hval_eq : P_rat.eval (2 ^ k : ℚ) = (((P_int (r + 1)).eval (2 ^ k : ℤ) : ℤ) : ℚ) := by
    have h := Polynomial.hom_eval₂ (P_int (r + 1)) (RingHom.id ℤ) (algebraMap ℤ ℚ) (2 ^ k : ℤ)
    have h2 : (algebraMap ℤ ℚ) (2 ^ k : ℤ) = (2 ^ k : ℚ) := by simp
    simp only [P_rat, Polynomial.eval_map, ← h2]
    exact h.symm
  rw [hval_eq] at hsq_rat
  have hsq_int : (P_int (r + 1)).eval (2 ^ k : ℤ) = t ^ 2 := by
    exact_mod_cast hsq_rat
  have hmod : (P_int (r + 1)).eval (2 ^ k : ℤ) % 4 = 2 :=
    hPint_mod r (2 ^ k : ℤ) ⟨2 ^ (k - 1), by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ]
      ring⟩
  exact not_sq_mod_four hmod t hsq_int

private lemma cyclotomic_nonsquare_odd_ge5 (k m : ℕ) (hk : 4 ≤ k) (hm5 : 5 ≤ m) (hmodd : ¬ 2 ∣ m)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ m) (α : ℂ)
    (hα_mem : α ∈ IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ))
    (hα_sq : α ^ 2 = (2 ^ k : ℂ) - (ζ + ζ⁻¹)) : False := by
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have hζL_mem : ζ ∈ L := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hlam_mem : ζ + ζ⁻¹ ∈ L := L.add_mem hζL_mem (L.inv_mem hζL_mem)
  have hαL_mem : α ∈ L := by
    have hle : IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ) ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx; simp only [Set.mem_singleton_iff] at hx; rwa [hx]
    exact hle hα_mem
  have : NeZero m := ⟨by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclotomicExtension {m} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ L hζ).mpr rfl
  have : NumberField L := IsCyclotomicExtension.numberField {m} ℚ L
  let ζL : L := ⟨ζ, hζL_mem⟩
  have hζL : IsPrimitiveRoot ζL m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  let ζO : NumberField.RingOfIntegers L := hζL.toInteger
  have hζO : IsPrimitiveRoot ζO m := hζL.toInteger_isPrimitiveRoot
  have hζinv_eq : (ζO ^ (m - 1) : L) = ζL⁻¹ := by
    apply mul_left_cancel₀ (hζL.ne_zero (by omega))
    calc ζL * (ζO ^ (m - 1) : L) = ζL * ζL ^ (m - 1) := by rfl
      _ = ζL ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ = 1 := hζL.pow_eq_one
      _ = ζL * ζL⁻¹ := (mul_inv_cancel₀ (hζL.ne_zero (by omega))).symm
  let αL : L := ⟨α, hαL_mem⟩
  have hαL_sq : αL ^ 2 = (2 ^ k : L) - (ζL + ζL⁻¹) := Subtype.ext hα_sq
  have hα_int : IsIntegral ℤ αL := by
    have hrhs : IsIntegral ℤ ((2 ^ k : L) - (ζL + ζL⁻¹)) := by
      have h1 : IsIntegral ℤ (2 ^ k : L) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := L) (x := (2 ^ k : ℤ)))
      have h2 : IsIntegral ℤ ζL := hζL.isIntegral (by omega)
      have h3 : IsIntegral ℤ ζL⁻¹ := by
        rw [← hζinv_eq]; exact (ζO ^ (m - 1)).2
      exact h1.sub (h2.add h3)
    exact IsIntegral.of_pow (by decide : 0 < 2) (hαL_sq.symm ▸ hrhs)
  let αO : NumberField.RingOfIntegers L := ⟨αL, hα_int⟩
  have hαO_sq : αO ^ 2 = (2 ^ k : NumberField.RingOfIntegers L) - (ζO + ζO ^ (m - 1)) := by
    apply Subtype.ext
    change αL ^ 2 = (2 ^ k : L) - (ζL + (ζO ^ (m - 1) : L))
    rw [hζinv_eq]; exact hαL_sq
  have : Ideal.IsMaximal (Ideal.span {(2 : ℤ)}) := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, hPmax, hPover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {(2 : ℤ)})
      (S := NumberField.RingOfIntegers L)
  have hPprime : P.IsPrime := hPmax.isPrime
  have hPram : P.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd 2 L P hmodd
  have h2_mem_P : (2 : NumberField.RingOfIntegers L) ∈ P := by
    have h := Ideal.over_def P (Ideal.span {(2 : ℤ)})
    have h2 : (2 : ℤ) ∈ Ideal.under ℤ P := by
      rw [← h]; exact Ideal.mem_span_singleton_self 2
    simpa [Ideal.under] using h2
  have h2_not_P2 : (2 : NumberField.RingOfIntegers L) ∉ P ^ 2 := by
    intro hmem
    have hle : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers L)) (Ideal.span {(2 : ℤ)}) ≤ P ^ 2 := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      simpa using hmem
    have := le_ramificationIdx_of_le_pow P hle
    omega
  have hq_mem_P2 : (2 ^ k : NumberField.RingOfIntegers L) ∈ P ^ 2 := by
    have hk2 : k = (k - 2) + 2 := by omega
    rw [hk2, pow_add, sq, sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2_mem_P h2_mem_P)
  let t : ℕ := (m + 1) / 2
  have ht2 : 2 * t = m + 1 := by omega
  have htm : t ≤ m := by omega
  let βO : NumberField.RingOfIntegers L := ζO ^ t + ζO ^ (m - t)
  have hβO_sq : βO ^ 2 = ζO + ζO ^ (m - 1) + 2 := by
    have hmul : ζO ^ t * ζO ^ (m - t) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' htm, hζO.pow_eq_one]
    have h1 : (ζO ^ t) ^ 2 = ζO := by
      rw [← pow_mul, mul_comm t 2, ht2, pow_succ, hζO.pow_eq_one, one_mul]
    have h2 : (ζO ^ (m - t)) ^ 2 = ζO ^ (m - 1) := by
      rw [← pow_mul, show (m - t) * 2 = m - 1 by omega]
    calc βO ^ 2 = (ζO ^ t) ^ 2 + (ζO ^ (m - t)) ^ 2 + 2 * (ζO ^ t * ζO ^ (m - t)) := by
          simp only [βO]; ring
      _ = ζO + ζO ^ (m - 1) + 2 := by rw [h1, h2, hmul, mul_one]
  have hid : (αO - βO) ^ 2 =
      (2 ^ k : NumberField.RingOfIntegers L) + 2 * (1 - βO ^ 2) + 2 * βO * (βO - αO) := by
    have hsum : αO ^ 2 + βO ^ 2 = (2 ^ k : NumberField.RingOfIntegers L) + 2 := by
      rw [hαO_sq, hβO_sq]; ring
    linear_combination hsum
  have hdiff_sq_P : (αO - βO) ^ 2 ∈ P := by
    rw [hid]
    have hqP : (2 ^ k : NumberField.RingOfIntegers L) ∈ P :=
      Ideal.pow_le_self (by decide : 2 ≠ 0) hq_mem_P2
    exact P.add_mem (P.add_mem hqP (P.mul_mem_right _ h2_mem_P))
      (P.mul_mem_right _ (P.mul_mem_right _ h2_mem_P))
  have hdiff_P : αO - βO ∈ P := hPprime.mem_of_pow_mem 2 hdiff_sq_P
  have hdiff_sq_P2 : (αO - βO) ^ 2 ∈ P ^ 2 := by
    rw [sq, sq]; exact Ideal.mul_mem_mul hdiff_P hdiff_P
  have hterm_P2 : 2 * βO * (βO - αO) ∈ P ^ 2 := by
    have hneg : βO - αO ∈ P := by
      have : βO - αO = -(αO - βO) := by ring
      rw [this]; exact P.neg_mem hdiff_P
    have hrew : 2 * βO * (βO - αO) = βO * (2 * (βO - αO)) := by ring
    rw [hrew, sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2_mem_P hneg)
  have h2_factor_P2 : (2 : NumberField.RingOfIntegers L) * (1 - βO ^ 2) ∈ P ^ 2 := by
    have heq : (2 : NumberField.RingOfIntegers L) * (1 - βO ^ 2) =
        (αO - βO) ^ 2 - (2 ^ k : NumberField.RingOfIntegers L) - 2 * βO * (βO - αO) := by
      linear_combination -hid
    rw [heq]
    exact (P ^ 2).sub_mem ((P ^ 2).sub_mem hdiff_sq_P2 hq_mem_P2) hterm_P2
  have hPne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(2 : ℤ)}) (by simp) P
  have h1_sub_β2 : 1 - βO ^ 2 ∈ P :=
    mem_of_mul_mem_prime_sq P hPne h2_not_P2 h2_factor_P2
  have hζ3_sub_one : ζO ^ 3 - 1 ∈ P := by
    have hmul : ζO * ζO ^ (m - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega), hζO.pow_eq_one]
    have hfac : ζO ^ 3 - 1 = (ζO - 1) * (-(ζO * (1 - βO ^ 2))) := by
      rw [hβO_sq]
      calc ζO ^ 3 - 1 = (ζO - 1) * (ζO ^ 2 + ζO + 1) := by ring
        _ = (ζO - 1) * (ζO ^ 2 + ζO + ζO * ζO ^ (m - 1)) := by rw [hmul]
        _ = (ζO - 1) * (-(ζO * (1 - (ζO + ζO ^ (m - 1) + 2)))) := by ring
    rw [hfac]
    exact P.mul_mem_left _ (P.neg_mem (P.mul_mem_left _ h1_sub_β2))
  let g := Nat.gcd m 3
  let r := m / g
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_left m 3
  have hg_dvd_3 : g ∣ 3 := Nat.gcd_dvd_right m 3
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m (by omega)
  have hr_ge2 : 2 ≤ r := by
    have hg_le3 : g ≤ 3 := Nat.le_of_dvd (by omega) hg_dvd_3
    have hrm : r * g = m := Nat.div_mul_cancel hg_dvd_m
    nlinarith only [hm5, hg_le3, hrm]
  have hζ3_prim : IsPrimitiveRoot (ζL ^ 3) r := by
    have h1 : IsPrimitiveRoot (ζL ^ g) r :=
      hζL.pow (by omega) (Nat.mul_div_cancel' hg_dvd_m).symm
    have h3g : 3 = g * (3 / g) := (Nat.mul_div_cancel' hg_dvd_3).symm
    have hcop : Nat.Coprime (3 / g) r := by
      have := Nat.coprime_div_gcd_div_gcd hg_pos
      simpa only [g, r] using this.symm
    rw [h3g, pow_mul]
    exact h1.pow_of_coprime (3 / g) hcop
  have : NeZero r := ⟨by omega⟩
  have hζ3_toInt : hζ3_prim.toInteger = ζO ^ 3 := Subtype.ext rfl
  have h2dvd : (2 : ℤ) ∣ Algebra.norm ℤ (hζ3_prim.toInteger - 1) := by
    rw [hζ3_toInt]
    exact two_dvd_norm_of_mem_prime_over_two P hζ3_sub_one
  have h2r : 2 ∣ r := IsPrimitiveRoot.prime_dvd_of_dvd_norm_sub_one hr_ge2 hζ3_prim h2dvd
  have h2m : 2 ∣ m := dvd_trans h2r (Nat.div_dvd_of_dvd hg_dvd_m)
  exact hmodd h2m

private lemma cyclotomic_nonsquare_two_mul_odd (k m : ℕ) (hk : 4 ≤ k) (hm3 : 3 ≤ m) (hmodd : ¬ 2 ∣ m)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 * m)) (α : ℂ)
    (hα_mem : α ∈ IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ))
    (hα_sq : α ^ 2 = (2 ^ k : ℂ) - (ζ + ζ⁻¹)) : False := by
  let η : ℂ := -ζ
  have hη : IsPrimitiveRoot η m := by
    rw [IsPrimitiveRoot.iff_def]
    constructor
    · have h2m : ζ ^ (2 * m) = 1 := hζ.pow_eq_one
      have hm_ne : ζ ^ m ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
      have hm_eq : ζ ^ m = -1 := by
        have hfac : (ζ ^ m - 1) * (ζ ^ m + 1) = 0 := by
          have : (ζ ^ m - 1) * (ζ ^ m + 1) = ζ ^ (2 * m) - 1 := by
            rw [two_mul, pow_add]; ring
          rw [this, h2m, sub_self]
        rcases mul_eq_zero.mp hfac with h | h
        · exact absurd (sub_eq_zero.mp h) hm_ne
        · exact eq_neg_of_add_eq_zero_left h
      have hodd : Odd m := Nat.odd_iff.mpr (by omega)
      rw [show η = (-1) * ζ by simp [η], mul_pow, hodd.neg_one_pow, hm_eq]
      ring
    · intro l hl
      have hl2 : ζ ^ (2 * l) = 1 := by
        have : η ^ (2 * l) = 1 := by rw [mul_comm, pow_mul, hl, one_pow]
        have heven : Even (2 * l) := ⟨l, by ring⟩
        rw [show η = (-1) * ζ by simp [η], mul_pow, heven.neg_one_pow, one_mul] at this
        exact this
      have h2m_dvd : 2 * m ∣ 2 * l := hζ.dvd_of_pow_eq_one (2 * l) hl2
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp h2m_dvd
  have hlam_eq : ζ + ζ⁻¹ = -(η + η⁻¹) := by
    simp only [η, inv_neg]; ring
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({η} : Set ℂ)
  have hηL_mem : η ∈ L := IntermediateField.mem_adjoin_simple_self ℚ η
  have hlam_mem : ζ + ζ⁻¹ ∈ L := by
    rw [hlam_eq]; exact L.neg_mem (L.add_mem hηL_mem (L.inv_mem hηL_mem))
  have hαL_mem : α ∈ L := by
    have hle : IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ) ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx; simp only [Set.mem_singleton_iff] at hx; rwa [hx]
    exact hle hα_mem
  have : NeZero m := ⟨by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclotomicExtension {m} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ L hη).mpr rfl
  have : NumberField L := IsCyclotomicExtension.numberField {m} ℚ L
  let ηL : L := ⟨η, hηL_mem⟩
  have hηL : IsPrimitiveRoot ηL m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
  let ηO : NumberField.RingOfIntegers L := hηL.toInteger
  have hηO : IsPrimitiveRoot ηO m := hηL.toInteger_isPrimitiveRoot
  have hηinv_eq : (ηO ^ (m - 1) : L) = ηL⁻¹ := by
    apply mul_left_cancel₀ (hηL.ne_zero (by omega))
    calc ηL * (ηO ^ (m - 1) : L) = ηL * ηL ^ (m - 1) := by rfl
      _ = ηL ^ m := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      _ = 1 := hηL.pow_eq_one
      _ = ηL * ηL⁻¹ := (mul_inv_cancel₀ (hηL.ne_zero (by omega))).symm
  let αL : L := ⟨α, hαL_mem⟩
  have hαL_sq : αL ^ 2 = (2 ^ k : L) + (ηL + ηL⁻¹) := by
    apply Subtype.ext
    change α ^ 2 = (2 ^ k : ℂ) + (η + η⁻¹)
    rw [hα_sq, hlam_eq]; ring
  have hα_int : IsIntegral ℤ αL := by
    have hrhs : IsIntegral ℤ ((2 ^ k : L) + (ηL + ηL⁻¹)) := by
      have h1 : IsIntegral ℤ (2 ^ k : L) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := L) (x := (2 ^ k : ℤ)))
      have h2 : IsIntegral ℤ ηL := hηL.isIntegral (by omega)
      have h3 : IsIntegral ℤ ηL⁻¹ := by rw [← hηinv_eq]; exact (ηO ^ (m - 1)).2
      exact h1.add (h2.add h3)
    exact IsIntegral.of_pow (by decide : 0 < 2) (hαL_sq.symm ▸ hrhs)
  let αO : NumberField.RingOfIntegers L := ⟨αL, hα_int⟩
  have hαO_sq : αO ^ 2 = (2 ^ k : NumberField.RingOfIntegers L) + (ηO + ηO ^ (m - 1)) := by
    apply Subtype.ext
    change αL ^ 2 = (2 ^ k : L) + (ηL + (ηO ^ (m - 1) : L))
    rw [hηinv_eq]; exact hαL_sq
  have : Ideal.IsMaximal (Ideal.span {(2 : ℤ)}) := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, hPmax, hPover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {(2 : ℤ)})
      (S := NumberField.RingOfIntegers L)
  have hPprime : P.IsPrime := hPmax.isPrime
  have hPram : P.ramificationIdx ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd 2 L P hmodd
  have h2_mem_P : (2 : NumberField.RingOfIntegers L) ∈ P := by
    have h := Ideal.over_def P (Ideal.span {(2 : ℤ)})
    have h2 : (2 : ℤ) ∈ Ideal.under ℤ P := by
      rw [← h]; exact Ideal.mem_span_singleton_self 2
    simpa [Ideal.under] using h2
  have h2_not_P2 : (2 : NumberField.RingOfIntegers L) ∉ P ^ 2 := by
    intro hmem
    have hle : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers L)) (Ideal.span {(2 : ℤ)}) ≤ P ^ 2 := by
      rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      simpa using hmem
    have := le_ramificationIdx_of_le_pow P hle
    omega
  have hq_mem_P2 : (2 ^ k : NumberField.RingOfIntegers L) ∈ P ^ 2 := by
    have hk2 : k = (k - 2) + 2 := by omega
    rw [hk2, pow_add, sq, sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2_mem_P h2_mem_P)
  let t : ℕ := (m + 1) / 2
  have ht2 : 2 * t = m + 1 := by omega
  have htm : t ≤ m := by omega
  let βO : NumberField.RingOfIntegers L := ηO ^ t + ηO ^ (m - t)
  have hβO_sq : βO ^ 2 = ηO + ηO ^ (m - 1) + 2 := by
    have hmul : ηO ^ t * ηO ^ (m - t) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' htm, hηO.pow_eq_one]
    have h1 : (ηO ^ t) ^ 2 = ηO := by
      rw [← pow_mul, mul_comm t 2, ht2, pow_succ, hηO.pow_eq_one, one_mul]
    have h2 : (ηO ^ (m - t)) ^ 2 = ηO ^ (m - 1) := by
      rw [← pow_mul, show (m - t) * 2 = m - 1 by omega]
    calc βO ^ 2 = (ηO ^ t) ^ 2 + (ηO ^ (m - t)) ^ 2 + 2 * (ηO ^ t * ηO ^ (m - t)) := by
          simp only [βO]; ring
      _ = ηO + ηO ^ (m - 1) + 2 := by rw [h1, h2, hmul, mul_one]
  have hid : (αO - βO) ^ 2 =
      (2 ^ k : NumberField.RingOfIntegers L) - 2 + 2 * βO * (βO - αO) := by
    have hdiff : αO ^ 2 - βO ^ 2 = (2 ^ k : NumberField.RingOfIntegers L) - 2 := by
      rw [hαO_sq, hβO_sq]; ring
    linear_combination hdiff
  have hdiff_sq_P : (αO - βO) ^ 2 ∈ P := by
    rw [hid]
    have hqP : (2 ^ k : NumberField.RingOfIntegers L) ∈ P :=
      Ideal.pow_le_self (by decide : 2 ≠ 0) hq_mem_P2
    exact P.add_mem (P.sub_mem hqP h2_mem_P)
      (P.mul_mem_right _ (P.mul_mem_right _ h2_mem_P))
  have hdiff_P : αO - βO ∈ P := hPprime.mem_of_pow_mem 2 hdiff_sq_P
  have hdiff_sq_P2 : (αO - βO) ^ 2 ∈ P ^ 2 := by
    rw [sq, sq]; exact Ideal.mul_mem_mul hdiff_P hdiff_P
  have hterm_P2 : 2 * βO * (βO - αO) ∈ P ^ 2 := by
    have hneg : βO - αO ∈ P := by
      have : βO - αO = -(αO - βO) := by ring
      rw [this]; exact P.neg_mem hdiff_P
    have hrew : 2 * βO * (βO - αO) = βO * (2 * (βO - αO)) := by ring
    rw [hrew, sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul h2_mem_P hneg)
  have h2_P2 : (2 : NumberField.RingOfIntegers L) ∈ P ^ 2 := by
    have heq : (2 : NumberField.RingOfIntegers L) =
        (2 ^ k : NumberField.RingOfIntegers L) + 2 * βO * (βO - αO) - (αO - βO) ^ 2 := by
      linear_combination hid
    rw [heq]
    exact (P ^ 2).sub_mem ((P ^ 2).add_mem hq_mem_P2 hterm_P2) hdiff_sq_P2
  exact h2_not_P2 h2_P2

private lemma cyclotomic_nonsquare_mixed (k a m : ℕ) (hk : 4 ≤ k) (ha : 2 ≤ a) (hm3 : 3 ≤ m)
    (hmodd : ¬ 2 ∣ m) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ (2 ^ a * m)) (α : ℂ)
    (hα_mem : α ∈ IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ))
    (hα_sq : α ^ 2 = (2 ^ k : ℂ) - (ζ + ζ⁻¹)) : False := by
  let d : ℕ := 2 ^ a * m
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  have hζL_mem : ζ ∈ L := IntermediateField.mem_adjoin_simple_self ℚ ζ
  have hlam_mem : ζ + ζ⁻¹ ∈ L := L.add_mem hζL_mem (L.inv_mem hζL_mem)
  have hαL_mem : α ∈ L := by
    have hle : IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ) ≤ L := by
      rw [IntermediateField.adjoin_le_iff]
      intro x hx; simp only [Set.mem_singleton_iff] at hx; rwa [hx]
    exact hle hα_mem
  have : NeZero d := ⟨by positivity⟩
  have : NeZero (2 ^ a) := ⟨by positivity⟩
  have : NeZero m := ⟨by omega⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclotomicExtension {d} ℚ L :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ L hζ).mpr rfl
  have : NumberField L := IsCyclotomicExtension.numberField {d} ℚ L
  let ζL : L := ⟨ζ, hζL_mem⟩
  have hζL : IsPrimitiveRoot ζL d := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζ
  let ζO : NumberField.RingOfIntegers L := hζL.toInteger
  have hζO : IsPrimitiveRoot ζO d := hζL.toInteger_isPrimitiveRoot
  have hcop : Nat.Coprime (2 ^ a) m := Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr hmodd)
  have hbez : ∃ u v : ℕ, u * m + v * 2 ^ a ≡ 1 [MOD d] := by
    have h1 := Nat.gcd_eq_gcd_ab (2 ^ a) m
    rw [hcop.gcd_eq_one] at h1
    push_cast at h1
    let u0 : ℤ := Nat.gcdB (2 ^ a) m
    let v0 : ℤ := Nat.gcdA (2 ^ a) m
    let u : ℕ := (u0 % (d : ℤ)).toNat
    let v : ℕ := (v0 % (d : ℤ)).toNat
    refine ⟨u, v, ?_⟩
    have hd_pos : (0 : ℤ) < d := by positivity
    have hu : (u : ℤ) = u0 % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg u0 (ne_of_gt hd_pos))
    have hv : (v : ℤ) = v0 % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg v0 (ne_of_gt hd_pos))
    rw [Nat.ModEq, ← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod]
    push_cast
    rw [hu, hv]
    have hcong : ((u0 % d) * m + (v0 % d) * 2 ^ a) % (d : ℤ) = (u0 * m + v0 * 2 ^ a) % (d : ℤ) := by
      rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod,
        Int.mul_emod (v0 % d), Int.emod_emod, ← Int.mul_emod, ← Int.add_emod]
    rw [hcong]
    have hsum : u0 * (m : ℤ) + v0 * (2 ^ a : ℤ) = 1 := by
      simp only [u0, v0]; linarith
    rw [hsum]
  obtain ⟨u, v, huv⟩ := hbez
  have hu_cop : Nat.Coprime u (2 ^ a) := by
    have h2 : 2 ^ a ∣ d := dvd_mul_right _ _
    have hmod : u * m ≡ 1 [MOD 2 ^ a] := by
      have h1 := huv.of_dvd h2
      have h0 : v * 2 ^ a ≡ 0 [MOD 2 ^ a] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      have h3 : u * m + v * 2 ^ a ≡ u * m + 0 [MOD 2 ^ a] := h0.add_left (u * m)
      exact h3.symm.trans h1
    exact Nat.coprime_of_mul_modEq_one m hmod
  have hv_cop : Nat.Coprime v m := by
    have hm_dvd : m ∣ d := dvd_mul_left _ _
    have hmod : v * 2 ^ a ≡ 1 [MOD m] := by
      have h1 := huv.of_dvd hm_dvd
      have h0 : u * m ≡ 0 [MOD m] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)
      have h3 : u * m + v * 2 ^ a ≡ 0 + v * 2 ^ a [MOD m] := h0.add_right (v * 2 ^ a)
      simpa using h3.symm.trans h1
    exact Nat.coprime_of_mul_modEq_one (2 ^ a) hmod
  let η2L : L := ζL ^ (u * m)
  let ηmL : L := ζL ^ (v * 2 ^ a)
  have hη2L : IsPrimitiveRoot η2L (2 ^ a) := by
    have hbase : IsPrimitiveRoot (ζL ^ m) (2 ^ a) :=
      hζL.pow (by positivity) (mul_comm _ _)
    rw [show η2L = (ζL ^ m) ^ u by simp [η2L, ← pow_mul, mul_comm]]
    exact hbase.pow_of_coprime u hu_cop
  have hηmL : IsPrimitiveRoot ηmL m := by
    have hbase : IsPrimitiveRoot (ζL ^ (2 ^ a)) m :=
      hζL.pow (by positivity) rfl
    rw [show ηmL = (ζL ^ (2 ^ a)) ^ v by simp [ηmL, ← pow_mul, mul_comm]]
    exact hbase.pow_of_coprime v hv_cop
  let η2O : NumberField.RingOfIntegers L := hη2L.toInteger
  let ηmO : NumberField.RingOfIntegers L := hηmL.toInteger
  have hη2O : IsPrimitiveRoot η2O (2 ^ a) := hη2L.toInteger_isPrimitiveRoot
  have hηmO : IsPrimitiveRoot ηmO m := hηmL.toInteger_isPrimitiveRoot
  have hζ_prod : ζO = η2O * ηmO := by
    apply Subtype.ext
    change ζL = ζL ^ (u * m) * ζL ^ (v * 2 ^ a)
    rw [← pow_add]
    have hd_gt1 : 1 < d := by
      have h4 : 4 ≤ 2 ^ a := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) ha
      dsimp only [d]; nlinarith only [h4, hm3]
    have hge1 : 1 ≤ u * m + v * 2 ^ a := by
      by_contra h0
      have heq0 : u * m + v * 2 ^ a = 0 := by omega
      rw [heq0] at huv
      have hmod0 : 0 % d = 1 % d := huv
      rw [Nat.zero_mod, Nat.mod_eq_of_lt hd_gt1] at hmod0
      omega
    have hdvd_sub : d ∣ (u * m + v * 2 ^ a - 1) :=
      (Nat.modEq_iff_dvd' hge1).mp huv.symm
    rcases hdvd_sub with ⟨s, hs⟩
    have hsum_eq : u * m + v * 2 ^ a = 1 + d * s := by omega
    rw [hsum_eq, pow_add, pow_one, pow_mul, hζL.pow_eq_one, one_pow, mul_one]
  let η2' : NumberField.RingOfIntegers L := η2O ^ (2 ^ a - 1)
  let ηm' : NumberField.RingOfIntegers L := ηmO ^ (m - 1)
  have hη2'_mul : η2' * η2O = 1 := by
    rw [show η2' * η2O = η2O ^ (2 ^ a) by
      simp only [η2', ← pow_succ]; congr 1
      exact Nat.sub_add_cancel (Nat.one_le_pow a 2 (by omega))]
    exact hη2O.pow_eq_one
  have hηm'_mul : ηm' * ηmO = 1 := by
    rw [show ηm' * ηmO = ηmO ^ m by
      simp only [ηm', ← pow_succ]; congr 1; exact Nat.sub_add_cancel (by omega)]
    exact hηmO.pow_eq_one
  have hζinv_eq : ((η2' * ηm' : NumberField.RingOfIntegers L) : L) = ζL⁻¹ := by
    apply mul_left_cancel₀ (hζL.ne_zero (by positivity))
    have hprodL : ζL = (η2O : L) * (ηmO : L) := congrArg (algebraMap _ L) hζ_prod
    have hmul : (η2O : L) * (ηmO : L) * ((η2' : L) * (ηm' : L)) = 1 := by
      have h1 : (η2' : L) * (η2O : L) = 1 := congrArg (algebraMap _ L) hη2'_mul
      have h2 : (ηm' : L) * (ηmO : L) = 1 := congrArg (algebraMap _ L) hηm'_mul
      calc (η2O : L) * (ηmO : L) * ((η2' : L) * (ηm' : L))
          = ((η2' : L) * (η2O : L)) * ((ηm' : L) * (ηmO : L)) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    calc ζL * ((η2' * ηm' : NumberField.RingOfIntegers L) : L)
        = (η2O : L) * (ηmO : L) * ((η2' : L) * (ηm' : L)) := by rw [hprodL]; rfl
      _ = 1 := hmul
      _ = ζL * ζL⁻¹ := (mul_inv_cancel₀ (hζL.ne_zero (by positivity))).symm
  let αL : L := ⟨α, hαL_mem⟩
  have hαL_sq : αL ^ 2 = (2 ^ k : L) - (ζL + ζL⁻¹) := Subtype.ext hα_sq
  have hα_int : IsIntegral ℤ αL := by
    have hrhs : IsIntegral ℤ ((2 ^ k : L) - (ζL + ζL⁻¹)) := by
      have h1 : IsIntegral ℤ (2 ^ k : L) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := L) (x := (2 ^ k : ℤ)))
      have h2 : IsIntegral ℤ ζL := hζL.isIntegral (by positivity)
      have h3 : IsIntegral ℤ ζL⁻¹ := by rw [← hζinv_eq]; exact (η2' * ηm').2
      exact h1.sub (h2.add h3)
    exact IsIntegral.of_pow (by decide : 0 < 2) (hαL_sq.symm ▸ hrhs)
  let αO : NumberField.RingOfIntegers L := ⟨αL, hα_int⟩
  have hαO_sq : αO ^ 2 = (2 ^ k : NumberField.RingOfIntegers L) - (η2O * ηmO + η2' * ηm') := by
    apply Subtype.ext
    change αL ^ 2 = (2 ^ k : L) - ((η2O * ηmO : NumberField.RingOfIntegers L) +
      ((η2' * ηm' : NumberField.RingOfIntegers L) : L))
    rw [← hζ_prod, hζinv_eq]
    exact hαL_sq
  have : Ideal.IsMaximal (Ideal.span {(2 : ℤ)}) := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P, hPmax, hPover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {(2 : ℤ)})
      (S := NumberField.RingOfIntegers L)
  have hPprime : P.IsPrime := hPmax.isPrime
  have hPne : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(2 : ℤ)}) (by simp) P
  have hd_eq : d = 2 ^ ((a - 1) + 1) * m := by
    simp only [d]; congr 1; congr 1; omega
  have hPram : P.ramificationIdx ℤ = 2 ^ (a - 1) := by
    have h := IsCyclotomicExtension.Rat.ramificationIdx_eq (n := d) (p := 2) (k := a - 1) (m := m)
      L P hd_eq hmodd
    simpa using h
  have hram_ge2 : 2 ≤ 2 ^ (a - 1) := by
    have ha1 : 1 ≤ a - 1 := by omega
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by omega) ha1
  have h2_mem_P2 : (2 : NumberField.RingOfIntegers L) ∈ P ^ 2 := by
    have hram' : (Ideal.span {(2 : ℤ)}).ramificationIdx' P = 2 ^ (a - 1) :=
      (Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(2 : ℤ)}) P (by simp)).trans hPram
    have hle : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers L)) (Ideal.span {(2 : ℤ)}) ≤ P ^ 2 :=
      Ideal.le_pow_of_le_ramificationIdx' (hram' ▸ hram_ge2)
    have h2in : (2 : NumberField.RingOfIntegers L) ∈
        Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers L)) (Ideal.span {(2 : ℤ)}) := by
      rw [Ideal.map_span, Set.image_singleton]
      simp
    exact hle h2in
  have hq_mem_P2 : (2 ^ k : NumberField.RingOfIntegers L) ∈ P ^ 2 := by
    have hk1 : k = (k - 1) + 1 := by omega
    have hq_eq : (2 ^ k : NumberField.RingOfIntegers L) = 2 ^ (k - 1) * 2 := by
      conv_lhs => rw [hk1, pow_succ]
    rw [hq_eq]
    exact Ideal.mul_mem_left _ _ h2_mem_P2
  let π : NumberField.RingOfIntegers L := η2O - 1
  have h2_eq_π_pow : Ideal.map (algebraMap ℤ (NumberField.RingOfIntegers L)) (Ideal.span {(2 : ℤ)}) =
      Ideal.span {π} ^ (2 ^ (a - 1)) := by
    let F2 : IntermediateField ℚ L := IntermediateField.adjoin ℚ ({η2L} : Set L)
    have hF2_cyc : IsCyclotomicExtension {2 ^ ((a - 1) + 1)} ℚ F2 := by
      rw [Nat.sub_add_cancel (by omega)]
      exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin _ _ _ F2 hη2L).mpr rfl
    have : NumberField F2 := NumberField.of_intermediateField F2
    let η2F : F2 := IntermediateField.AdjoinSimple.gen ℚ η2L
    have hη2F : IsPrimitiveRoot η2F (2 ^ ((a - 1) + 1)) := by
      rw [Nat.sub_add_cancel (by omega)]
      exact IsPrimitiveRoot.coe_submonoidClass_iff.mp hη2L
    have hmapF2 := IsCyclotomicExtension.Rat.map_eq_span_zeta_sub_one_pow 2 (a - 1) hη2F
    have hfinF2 : Module.finrank ℚ F2 = 2 ^ (a - 1) := by
      rw [IsCyclotomicExtension.Rat.finrank (2 ^ ((a - 1) + 1)) F2,
        Nat.totient_prime_pow Nat.prime_two (by omega)]
      simp
    rw [hfinF2] at hmapF2
    let f : NumberField.RingOfIntegers F2 →+* NumberField.RingOfIntegers L :=
      algebraMap (NumberField.RingOfIntegers F2) (NumberField.RingOfIntegers L)
    have hpush := congrArg (Ideal.map f) hmapF2
    simp only [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at hpush
    have hf_gen : f (hη2F.toInteger - 1) = π := by
      apply Subtype.ext
      rfl
    have hf_two : f (algebraMap ℤ (NumberField.RingOfIntegers F2) (2 : ℕ)) =
        algebraMap ℤ (NumberField.RingOfIntegers L) 2 := by
      simp only [f, map_ofNat, Nat.cast_ofNat]
    rw [hf_gen, hf_two] at hpush
    rw [Ideal.map_span, Set.image_singleton]
    exact hpush
  have hπ_mem_P : π ∈ P := by
    have h2in : (2 : NumberField.RingOfIntegers L) ∈ P := Ideal.pow_le_self (by decide : 2 ≠ 0) h2_mem_P2
    have hle : Ideal.span {π} ^ (2 ^ (a - 1)) ≤ P := by
      rw [← h2_eq_π_pow, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
      simpa using h2in
    have hpow : π ^ (2 ^ (a - 1)) ∈ P := hle (by
      rw [Ideal.span_singleton_pow]; exact Ideal.mem_span_singleton_self _)
    exact hPprime.mem_of_pow_mem (2 ^ (a - 1)) hpow
  have hπ_not_P2 : π ∉ P ^ 2 := by
    intro hmem
    have h1 : Ideal.span {π} ≤ P ^ 2 := (Ideal.span_singleton_le_iff_mem (P ^ 2)).mpr hmem
    have h2 : Ideal.span {π} ^ (2 ^ (a - 1)) ≤ (P ^ 2) ^ (2 ^ (a - 1)) :=
      Ideal.dvd_iff_le.mp (pow_dvd_pow_of_dvd (Ideal.dvd_iff_le.mpr h1) _)
    rw [← h2_eq_π_pow, ← pow_mul] at h2
    have hle := le_ramificationIdx_of_le_pow P h2
    rw [hPram] at hle
    have hpos : 0 < 2 ^ (a - 1) := by positivity
    omega
  let t : ℕ := (m + 1) / 2
  have ht2 : 2 * t = m + 1 := by omega
  have htm : t ≤ m := by omega
  let βO : NumberField.RingOfIntegers L := ηmO ^ t + ηmO ^ (m - t)
  have hβO_sq : βO ^ 2 = ηmO + ηm' + 2 := by
    have hmul : ηmO ^ t * ηmO ^ (m - t) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' htm, hηmO.pow_eq_one]
    have h1 : (ηmO ^ t) ^ 2 = ηmO := by
      rw [← pow_mul, mul_comm t 2, ht2, pow_succ, hηmO.pow_eq_one, one_mul]
    have h2 : (ηmO ^ (m - t)) ^ 2 = ηm' := by
      rw [← pow_mul, show (m - t) * 2 = m - 1 by omega]
    calc βO ^ 2 = (ηmO ^ t) ^ 2 + (ηmO ^ (m - t)) ^ 2 + 2 * (ηmO ^ t * ηmO ^ (m - t)) := by
          simp only [βO]; ring
      _ = ηmO + ηm' + 2 := by rw [h1, h2, hmul, mul_one]
  have hlam_diff : (η2O * ηmO + η2' * ηm') - (ηmO + ηm') =
      π * (ηmO - ηm') + π ^ 2 * η2' * ηm' := by
    have hη2_eq : η2O = 1 + π := by simp only [π]; ring
    have hη2'_eq : η2' - 1 = -(η2' * π) := by
      have h1 : η2' * (1 + π) = 1 := by rw [← hη2_eq]; exact hη2'_mul
      calc η2' - 1 = η2' - η2' * (1 + π) := by rw [h1]
        _ = -(η2' * π) := by ring
    calc (η2O * ηmO + η2' * ηm') - (ηmO + ηm')
        = (η2O - 1) * ηmO + (η2' - 1) * ηm' := by ring
      _ = π * ηmO + (-(η2' * π)) * ηm' := by rw [show η2O - 1 = π from rfl, hη2'_eq]
      _ = π * (ηmO - ηm') + π * (-(η2' - 1)) * ηm' := by ring
      _ = π * (ηmO - ηm') + π * (η2' * π) * ηm' := by rw [hη2'_eq, neg_neg]
      _ = π * (ηmO - ηm') + π ^ 2 * η2' * ηm' := by ring
  have hid : (αO - βO) ^ 2 =
      (2 ^ k : NumberField.RingOfIntegers L) + 2 - 2 * αO * βO -
      (π * (ηmO - ηm') + π ^ 2 * η2' * ηm') := by
    have hsum : αO ^ 2 + βO ^ 2 =
        (2 ^ k : NumberField.RingOfIntegers L) + 2 - ((η2O * ηmO + η2' * ηm') - (ηmO + ηm')) := by
      rw [hαO_sq, hβO_sq]; ring
    rw [hlam_diff] at hsum
    calc (αO - βO) ^ 2 = (αO ^ 2 + βO ^ 2) - 2 * αO * βO := by ring
      _ = (2 ^ k : NumberField.RingOfIntegers L) + 2 - 2 * αO * βO -
          (π * (ηmO - ηm') + π ^ 2 * η2' * ηm') := by rw [hsum]; ring
  have hdiff_sq_P : (αO - βO) ^ 2 ∈ P := by
    rw [hid]
    have h2P : (2 : NumberField.RingOfIntegers L) ∈ P := Ideal.pow_le_self (by decide : 2 ≠ 0) h2_mem_P2
    have hqP : (2 ^ k : NumberField.RingOfIntegers L) ∈ P := Ideal.pow_le_self (by decide : 2 ≠ 0) hq_mem_P2
    have hπ2_P : π ^ 2 * η2' * ηm' ∈ P := by
      rw [sq]
      exact P.mul_mem_right _ (P.mul_mem_right _ (P.mul_mem_right _ hπ_mem_P))
    exact P.sub_mem
      (P.sub_mem (P.add_mem hqP h2P) (P.mul_mem_right _ (P.mul_mem_right _ h2P)))
      (P.add_mem (P.mul_mem_right _ hπ_mem_P) hπ2_P)
  have hdiff_P : αO - βO ∈ P := hPprime.mem_of_pow_mem 2 hdiff_sq_P
  have hdiff_sq_P2 : (αO - βO) ^ 2 ∈ P ^ 2 := by
    rw [sq, sq]; exact Ideal.mul_mem_mul hdiff_P hdiff_P
  have hπ2_P2 : π ^ 2 * η2' * ηm' ∈ P ^ 2 := by
    rw [sq, sq]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hπ_mem_P hπ_mem_P))
  have hπ_factor_P2 : π * (ηmO - ηm') ∈ P ^ 2 := by
    have heq : π * (ηmO - ηm') =
        (2 ^ k : NumberField.RingOfIntegers L) + 2 - 2 * αO * βO - (αO - βO) ^ 2 -
        π ^ 2 * η2' * ηm' := by
      rw [hid]; ring
    rw [heq]
    exact (P ^ 2).sub_mem ((P ^ 2).sub_mem ((P ^ 2).sub_mem ((P ^ 2).add_mem hq_mem_P2 h2_mem_P2)
      ((P ^ 2).mul_mem_right _ ((P ^ 2).mul_mem_right _ h2_mem_P2))) hdiff_sq_P2) hπ2_P2
  have hηm_diff_P : ηmO - ηm' ∈ P :=
    mem_of_mul_mem_prime_sq P hPne hπ_not_P2 hπ_factor_P2
  have hηm2_sub_one_P : ηmO ^ 2 - 1 ∈ P := by
    have hfac : ηmO ^ 2 - 1 = ηmO * (ηmO - ηm') := by
      calc ηmO ^ 2 - 1 = ηmO ^ 2 - ηm' * ηmO := by rw [hηm'_mul]
        _ = ηmO * (ηmO - ηm') := by ring
    rw [hfac]
    exact P.mul_mem_left _ hηm_diff_P
  have hηm2_prim : IsPrimitiveRoot (ηmL ^ 2) m :=
    hηmL.pow_of_coprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr hmodd)
  have hηm2_toInt : hηm2_prim.toInteger = ηmO ^ 2 := Subtype.ext rfl
  have h2dvd : (2 : ℤ) ∣ Algebra.norm ℤ (hηm2_prim.toInteger - 1) := by
    rw [hηm2_toInt]
    exact two_dvd_norm_of_mem_prime_over_two P hηm2_sub_one_P
  have h2m : 2 ∣ m := IsPrimitiveRoot.prime_dvd_of_dvd_norm_sub_one (by omega) hηm2_prim h2dvd
  exact hmodd h2m

private lemma cyclotomic_nonsquare (k d : ℕ) (hk : 4 ≤ k) (hd : 1 ≤ d) (hd4 : d ≠ 4)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ d) (α : ℂ)
    (hα_mem : α ∈ IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ))
    (hα_sq : α ^ 2 = (2 ^ k : ℂ) - (ζ + ζ⁻¹)) : False := by
  let a : ℕ := d.factorization 2
  let m : ℕ := d / 2 ^ a
  have hpow_dvd : 2 ^ a ∣ d := Nat.ordProj_dvd d 2
  have hd_eq : d = 2 ^ a * m := (Nat.mul_div_cancel' hpow_dvd).symm
  have hm_pos : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpow_dvd) (by positivity)
  have hmodd : ¬ 2 ∣ m := by
    intro h2m
    have hpow_succ : 2 ^ (a + 1) ∣ d := by
      rw [pow_succ, hd_eq]
      exact mul_dvd_mul_left (2 ^ a) h2m
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow_succ
    omega
  have h_rat_sq_int : ∀ c : ℤ, α ^ 2 = (c : ℂ) → ∃ t : ℤ, c = t ^ 2 := by
    intro c hc
    have hlam_eq : ζ + ζ⁻¹ = (2 ^ k : ℂ) - (c : ℂ) := by
      linear_combination -hc + hα_sq
    have hα_rat : α ∈ (⊥ : IntermediateField ℚ ℂ) := by
      have hle : IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ) ≤ ⊥ := by
        rw [IntermediateField.adjoin_le_iff]
        intro x hx
        simp only [Set.mem_singleton_iff] at hx
        rw [hx, hlam_eq]
        have : (2 ^ k : ℂ) - (c : ℂ) = algebraMap ℚ ℂ ((2 ^ k : ℚ) - (c : ℚ)) := by
          simp
        rw [this]
        exact IntermediateField.algebraMap_mem ⊥ _
      exact hle hα_mem
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp hα_rat
    simp only [eq_ratCast] at hr
    have hr_sq : r ^ 2 = (c : ℚ) := by
      have : ((r ^ 2 : ℚ) : ℂ) = (c : ℂ) := by
        push_cast; rw [hr]; exact hc
      exact_mod_cast this
    have hr_int : IsIntegral ℤ r := by
      have h1 : IsIntegral ℤ (c : ℚ) := by
        simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := c))
      exact IsIntegral.of_pow (by decide : 0 < 2) (hr_sq.symm ▸ h1)
    obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
    simp only [eq_intCast] at ht
    refine ⟨t, ?_⟩
    have : (c : ℚ) = (t : ℚ) ^ 2 := by rw [← hr_sq, ht]
    exact_mod_cast this
  by_cases hm1 : m = 1
  · have hd2a : d = 2 ^ a := by rw [hd_eq, hm1, mul_one]
    rcases a with _ | _ | _ | r
    · have hd1 : d = 1 := by simpa using hd2a
      have hζ1 : ζ = 1 := by rw [hd1] at hζ; simpa using hζ.pow_eq_one
      have hsq : α ^ 2 = ((2 ^ k - 2 : ℤ) : ℂ) := by
        rw [hα_sq, hζ1]; push_cast; ring
      obtain ⟨t, ht⟩ := h_rat_sq_int (2 ^ k - 2) hsq
      have h4 : (4 : ℤ) ∣ (2 ^ k : ℤ) := by
        refine ⟨2 ^ (k - 2), ?_⟩
        have hk2 : k = (k - 2) + 2 := by omega
        conv_lhs => rw [hk2, pow_add]
        ring
      rcases h4 with ⟨u, hu⟩
      exact not_sq_mod_four (by rw [hu]; omega) t ht
    · have hd2 : d = 2 := by simpa using hd2a
      have hζ2 : ζ = -1 := by rw [hd2] at hζ; exact hζ.eq_neg_one_of_two_right
      have hsq : α ^ 2 = ((2 ^ k + 2 : ℤ) : ℂ) := by
        rw [hα_sq, hζ2]; push_cast; ring
      obtain ⟨t, ht⟩ := h_rat_sq_int (2 ^ k + 2) hsq
      have h4 : (4 : ℤ) ∣ (2 ^ k : ℤ) := by
        refine ⟨2 ^ (k - 2), ?_⟩
        have hk2 : k = (k - 2) + 2 := by omega
        conv_lhs => rw [hk2, pow_add]
        ring
      rcases h4 with ⟨u, hu⟩
      exact not_sq_mod_four (by rw [hu]; omega) t ht
    · exfalso; exact hd4 (by simpa using hd2a)
    · rw [hd2a] at hζ
      exact cyclotomic_nonsquare_two_pow k r hk ζ hζ α hα_mem hα_sq
  · have hm3 : 3 ≤ m := by
      have : m ≠ 2 := fun h => hmodd (by rw [h])
      omega
    rcases a with _ | _ | r
    · have hdm : d = m := by simpa using hd_eq
      rw [hdm] at hζ
      by_cases hm3eq : m = 3
      · rw [hm3eq] at hζ
        have h3 : ζ ^ 3 = 1 := hζ.pow_eq_one
        have h1ne : ζ ≠ 1 := hζ.ne_one (by norm_num)
        have hcyc : ζ ^ 2 + ζ + 1 = 0 := by
          have hfac : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by
            have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = ζ ^ 3 - 1 := by ring
            rw [this, h3, sub_self]
          exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1ne)
        have hζ_ne : ζ ≠ 0 := hζ.ne_zero (by norm_num)
        have hlam3 : ζ + ζ⁻¹ = -1 := by
          apply mul_left_cancel₀ hζ_ne
          calc ζ * (ζ + ζ⁻¹) = ζ ^ 2 + ζ * ζ⁻¹ := by ring
            _ = ζ ^ 2 + 1 := by rw [mul_inv_cancel₀ hζ_ne]
            _ = -ζ := by linear_combination hcyc
            _ = ζ * (-1) := by ring
        have hsq : α ^ 2 = ((2 ^ k + 1 : ℤ) : ℂ) := by
          rw [hα_sq, hlam3]; push_cast; ring
        obtain ⟨t, ht⟩ := h_rat_sq_int (2 ^ k + 1) hsq
        have hnat : (t.natAbs - 1) * (t.natAbs + 1) = 2 ^ k := by
          have h1 : (t.natAbs : ℤ) ^ 2 = 2 ^ k + 1 := by
            rw [Int.natAbs_sq]; exact ht.symm
          have h2 : t.natAbs ^ 2 = 2 ^ k + 1 := by exact_mod_cast h1
          have ht_ge1 : 1 ≤ t.natAbs := by
            by_contra h0; have : t.natAbs = 0 := by omega
            have hpos : 0 < 2 ^ k := by positivity
            rw [this] at h2; omega
          have h3 : (t.natAbs - 1) * (t.natAbs + 1) + 1 = t.natAbs ^ 2 := by
            zify [ht_ge1]; ring
          omega
        have hdvd1 : (t.natAbs - 1) ∣ 2 ^ k := ⟨t.natAbs + 1, hnat.symm⟩
        have hdvd2 : (t.natAbs + 1) ∣ 2 ^ k := ⟨t.natAbs - 1, by rw [mul_comm]; exact hnat.symm⟩
        have hpow1 := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
        have hpow2 := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
        rcases hpow1 with ⟨i, _, hi⟩
        rcases hpow2 with ⟨j, _, hj⟩
        have hdiff : 2 ^ j - 2 ^ i = 2 := by
          have ht_ge1 : 1 ≤ t.natAbs := by
            by_contra h0; have : t.natAbs = 0 := by omega
            have hpos : 0 < 2 ^ k := by positivity
            rw [this] at hnat; simp at hnat; omega
          omega
        have hij : i < j := by
          by_contra hge
          have : 2 ^ j ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hi_le1 : i ≤ 1 := by
          by_contra hi2
          have h4i : 4 ∣ 2 ^ i := by
            refine ⟨2 ^ (i - 2), ?_⟩
            have : i = (i - 2) + 2 := by omega
            conv_lhs => rw [this, pow_add]
            ring
          have h4j : 4 ∣ 2 ^ j := by
            refine ⟨2 ^ (j - 2), ?_⟩
            have : j = (j - 2) + 2 := by omega
            conv_lhs => rw [this, pow_add]
            ring
          have h4d : 4 ∣ (2 ^ j - 2 ^ i) := Nat.dvd_sub h4j h4i
          rw [hdiff] at h4d; omega
        have h2j_le4 : 2 ^ j ≤ 4 := by
          have h2i_le2 : 2 ^ i ≤ 2 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi_le1 with rfl | rfl <;> norm_num
          omega
        have hprod_le : 2 ^ k ≤ 8 := by
          rw [← hnat, hi, hj]
          have h2i_le2 : 2 ^ i ≤ 2 := by
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi_le1 with rfl | rfl <;> norm_num
          exact Nat.mul_le_mul h2i_le2 h2j_le4
        have h16 : 16 ≤ 2 ^ k := by
          calc 16 = 2 ^ 4 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
        omega
      · have hm5 : 5 ≤ m := by
          have : m ≠ 4 := fun h => hmodd (by rw [h]; decide)
          omega
        exact cyclotomic_nonsquare_odd_ge5 k m hk hm5 hmodd ζ hζ α hα_mem hα_sq
    · have hd2m : d = 2 * m := by simpa using hd_eq
      rw [hd2m] at hζ
      exact cyclotomic_nonsquare_two_mul_odd k m hk hm3 hmodd ζ hζ α hα_mem hα_sq
    · rw [hd_eq] at hζ
      exact cyclotomic_nonsquare_mixed k (r + 2) m hk (by omega) hm3 hmodd ζ hζ α hα_mem hα_sq

/- Section 4: Even/odd polynomial root-sum theorem and main spectral theorem -/

private lemma poly_roots_sum_and_cube (k : ℕ) (hk : 4 ≤ k) :
    ∀ n : ℕ, ∀ P : ℚ[X], P.natDegree = n → P.Monic →
    (∀ α ∈ (P.map (algebraMap ℚ ℂ)).roots,
      α = 0 ∨ ∃ d ≥ 1, ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧ α ^ 2 = (2 ^ k : ℂ) - (ζ + ζ⁻¹)) →
    ((P.map (algebraMap ℚ ℂ)).roots.map (fun α => (2 ^ k : ℂ) * α - α ^ 3)).sum = 0 ∧
    ((Odd k → (P.map (algebraMap ℚ ℂ)).roots.sum = 0) ∧
     (Even k → ∃ m : ℤ, (P.map (algebraMap ℚ ℂ)).roots.sum = (m : ℂ) * (2 ^ (k / 2) : ℂ))) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hPdeg hPmon hProots
    by_cases hn0 : n = 0
    · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmon (by omega)
      subst hP1
      refine ⟨by simp, ?_, ?_⟩
      · intro _; simp
      · intro _; exact ⟨0, by simp⟩
    · have hPdeg_pos : 0 < P.natDegree := by omega
      by_cases hirr : Irreducible P
      · have hPC_deg : (P.map (algebraMap ℚ ℂ)).degree ≠ 0 := by
          rw [Polynomial.degree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
          intro h0
          have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
          omega
        obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℚ ℂ)) hPC_deg
        have hPC_ne : P.map (algebraMap ℚ ℂ) ≠ 0 :=
          (hPmon.map (algebraMap ℚ ℂ)).ne_zero
        have hα_mem_roots : α ∈ (P.map (algebraMap ℚ ℂ)).roots :=
          (Polynomial.mem_roots hPC_ne).mpr hα_root
        have hα_aeval : aeval α P = 0 := by
          rw [aeval_def, ← Polynomial.eval_map]; exact hα_root
        have hα_int : IsIntegral ℚ α := ⟨P, hPmon, hα_aeval⟩
        have hmin_eq : minpoly ℚ α = P :=
          (minpoly.eq_of_irreducible_of_monic hirr hα_aeval hPmon).symm
        rcases hProots α hα_mem_roots with rfl | ⟨d, hd, ζ, hζ, hα_sq⟩
        · have hP_eq_X : P = X := by
            rw [← hmin_eq]
            exact (minpoly.eq_of_irreducible_of_monic (A := ℚ) (x := (0 : ℂ))
              Polynomial.irreducible_X (by simp) monic_X).symm
          subst hP_eq_X
          refine ⟨by simp, ?_, ?_⟩
          · intro _; simp
          · intro _; exact ⟨0, by simp⟩
        · by_cases hd4 : d = 4
          · subst hd4
            have hζ4 : ζ ^ 4 = 1 := hζ.pow_eq_one
            have hζ2ne : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
            have hζ2eq : ζ ^ 2 = -1 := by
              have hfac : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by
                have : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = ζ ^ 4 - 1 := by ring
                rw [this, hζ4, sub_self]
              exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζ2ne) |>
                eq_neg_of_add_eq_zero_left
            have hζne : ζ ≠ 0 := hζ.ne_zero (by norm_num)
            have hlam0 : ζ + ζ⁻¹ = 0 := by
              apply mul_left_cancel₀ hζne
              calc ζ * (ζ + ζ⁻¹) = ζ ^ 2 + ζ * ζ⁻¹ := by ring
                _ = -1 + 1 := by rw [hζ2eq, mul_inv_cancel₀ hζne]
                _ = 0 := by ring
                _ = ζ * 0 := by ring
            have hα_sq_q : α ^ 2 = (2 ^ k : ℂ) := by rw [hα_sq, hlam0, sub_zero]
            let Q2 : ℚ[X] := X ^ 2 - C (2 ^ k : ℚ)
            have hQ2_monic : Q2.Monic :=
              (monic_X_pow 2).sub_of_left (by
                calc (C (2 ^ k : ℚ)).degree ≤ 0 := degree_C_le
                  _ < 2 := by decide
                  _ = (X ^ 2 : ℚ[X]).degree := (degree_X_pow 2).symm)
            have hQ2_deg : Q2.natDegree = 2 := by
              rw [natDegree_sub_eq_left_of_natDegree_lt]
              · exact natDegree_X_pow 2
              · rw [natDegree_C, natDegree_X_pow]; omega
            have hQ2_root : aeval α Q2 = 0 := by
              simp [Q2, hα_sq_q]
            have hP_dvd_Q2 : P ∣ Q2 := by
              rw [← hmin_eq]; exact minpoly.dvd ℚ α hQ2_root
            have hcube : ((P.map (algebraMap ℚ ℂ)).roots.map
                (fun β => (2 ^ k : ℂ) * β - β ^ 3)).sum = 0 := by
              refine Multiset.sum_eq_zero fun y hy => ?_
              rcases Multiset.mem_map.mp hy with ⟨β, hβ_mem, rfl⟩
              have hβ_root : (P.map (algebraMap ℚ ℂ)).IsRoot β :=
                (Polynomial.mem_roots hPC_ne).mp hβ_mem
              have hβ_Q2 : (Q2.map (algebraMap ℚ ℂ)).IsRoot β := by
                rcases hP_dvd_Q2 with ⟨R, hR⟩
                rw [hR, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul,
                  hβ_root.eq_zero, zero_mul]
              have hβ_sq : β ^ 2 = (2 ^ k : ℂ) := by
                have : β ^ 2 - (2 ^ k : ℂ) = 0 := by
                  simpa [Q2, Polynomial.IsRoot.def] using hβ_Q2
                exact sub_eq_zero.mp this
              calc (2 ^ k : ℂ) * β - β ^ 3 = β * ((2 ^ k : ℂ) - β ^ 2) := by ring
                _ = 0 := by rw [hβ_sq, sub_self, mul_zero]
            refine ⟨hcube, ?_, ?_⟩
            · intro hodd
              have hno_rat : ∀ r : ℚ, r ^ 2 ≠ (2 ^ k : ℚ) := by
                intro r hr
                have hr_int : IsIntegral ℤ r := by
                  have h1 : IsIntegral ℤ (2 ^ k : ℚ) := by
                    simpa using (isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := (2 ^ k : ℤ)))
                  exact IsIntegral.of_pow (by decide : 0 < 2) (hr.symm ▸ h1)
                obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr_int
                simp only [eq_intCast] at hz
                have hz_sq : z ^ 2 = (2 ^ k : ℤ) := by
                  have : (z : ℚ) ^ 2 = (2 ^ k : ℚ) := by rw [hz]; exact hr
                  exact_mod_cast this
                have hnat : z.natAbs ^ 2 = 2 ^ k := by
                  have h1 : (z.natAbs : ℤ) ^ 2 = (2 ^ k : ℤ) := by
                    rw [Int.natAbs_sq]; exact hz_sq
                  exact_mod_cast h1
                have hfac := congrArg (fun x : ℕ => x.factorization 2) hnat
                rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hfac
                rcases hodd with ⟨m, hm⟩
                omega
              have hP_deg2 : P.natDegree = 2 := by
                have hle : P.natDegree ≤ 2 := by
                  rw [← hQ2_deg]
                  exact Polynomial.natDegree_le_of_dvd hP_dvd_Q2 hQ2_monic.ne_zero
                by_contra hne2
                have hdeg1 : P.natDegree = 1 := by omega
                let r0 : ℚ := -P.coeff 0
                have hP_lin : P = X - C r0 := by
                  ext j
                  rcases j with _ | _ | j
                  · simp [r0]
                  · have h1 : P.coeff 1 = 1 := by rw [← hdeg1]; exact hPmon.leadingCoeff
                    simp [h1]
                  · have h0 : P.coeff (j + 2) = 0 :=
                      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                    simp [h0, Polynomial.coeff_X]
                have hroot_r : Q2.IsRoot r0 := by
                  rcases hP_dvd_Q2 with ⟨R, hR⟩
                  rw [hR, hP_lin, Polynomial.IsRoot.def, Polynomial.eval_mul,
                    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]
                have hsq_r : r0 ^ 2 = (2 ^ k : ℚ) := by
                  have : r0 ^ 2 - (2 ^ k : ℚ) = 0 := by
                    simpa [Q2, Polynomial.IsRoot.def] using hroot_r
                  exact sub_eq_zero.mp this
                exact hno_rat r0 hsq_r
              have hP_eq_Q2 : P = Q2 :=
                (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hPmon hQ2_monic
                  hP_dvd_Q2 (by omega)).symm
              rw [hP_eq_Q2]
              have hmap_Q2 : Q2.map (algebraMap ℚ ℂ) =
                  (X - C α) * (X - C (-α)) := by
                have hsq : C α * C α = C (2 ^ k : ℂ) := by
                  rw [← map_mul, ← sq, hα_sq_q]
                simp only [Q2, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
                  Polynomial.map_C]
                rw [map_pow, map_ofNat, ← hsq, map_neg]; ring
              rw [hmap_Q2, Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
                Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
              simp
            · intro heven
              let t : ℕ := k / 2
              have h2t : 2 * t = k := by rcases heven with ⟨s, hs⟩; omega
              have hQ2_fac : Q2 = (X - C (2 ^ t : ℚ)) * (X - C (-(2 ^ t : ℚ))) := by
                have hsq : C (2 ^ t : ℚ) * C (2 ^ t : ℚ) = C (2 ^ k : ℚ) := by
                  rw [← map_mul, ← pow_add, show t + t = 2 * t by ring, h2t]
                simp only [Q2]
                rw [← hsq, map_neg]; ring
              have hP_dvd_or : P ∣ (X - C (2 ^ t : ℚ)) ∨ P ∣ (X - C (-(2 ^ t : ℚ))) := by
                have hP_prime : Prime P := (UniqueFactorizationMonoid.irreducible_iff_prime).mp hirr
                rw [hQ2_fac] at hP_dvd_Q2
                exact hP_prime.dvd_or_dvd hP_dvd_Q2
              rcases hP_dvd_or with h1 | h2
              · have hPeq : P = X - C (2 ^ t : ℚ) :=
                  (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hPmon (monic_X_sub_C _) h1
                    (by rw [natDegree_X_sub_C]; omega)).symm
                refine ⟨1, ?_⟩
                rw [hPeq, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
                  Polynomial.roots_X_sub_C]
                simp [t]
              · have hPeq : P = X - C (-(2 ^ t : ℚ)) :=
                  (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hPmon (monic_X_sub_C _) h2
                    (by rw [natDegree_X_sub_C]; omega)).symm
                refine ⟨-1, ?_⟩
                rw [hPeq, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
                  Polynomial.roots_X_sub_C]
                simp [t]
          · let P0 : ℚ[X] := ∑ j ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * j)) * X ^ j
            let P1 : ℚ[X] := ∑ j ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * j + 1)) * X ^ j
            have hP_split : P = P0.comp (X ^ 2) + X * P1.comp (X ^ 2) := by
              have hP0_comp : P0.comp (X ^ 2) =
                  ∑ j ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * j)) * X ^ (2 * j) := by
                simp only [P0, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
                  Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
              have hP1_comp : X * P1.comp (X ^ 2) =
                  ∑ j ∈ Finset.range (P.natDegree / 2 + 1), C (P.coeff (2 * j + 1)) * X ^ (2 * j + 1) := by
                simp only [P1, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
                  Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [pow_succ]; ring
              rw [hP0_comp, hP1_comp]
              ext m
              simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_add,
                Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
              rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
              · have hm_eq : m = 2 * r := by omega
                rw [hm_eq]
                have hodd0 : ∑ x ∈ Finset.range (P.natDegree / 2 + 1),
                    P.coeff (2 * x + 1) * (if 2 * r = 2 * x + 1 then 1 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun x _ => ?_
                  have : 2 * r ≠ 2 * x + 1 := by omega
                  simp [this]
                rw [hodd0, add_zero]
                by_cases hr_in : r ∈ Finset.range (P.natDegree / 2 + 1)
                · rw [Finset.sum_eq_single r]
                  · simp
                  · intro x _ hxr
                    have : 2 * r ≠ 2 * x := by omega
                    simp [this]
                  · intro h; exact absurd hr_in h
                · have hr_gt : P.natDegree < 2 * r := by
                    simp only [Finset.mem_range] at hr_in; omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr_gt]
                  symm
                  refine Finset.sum_eq_zero fun x hx => ?_
                  simp only [Finset.mem_range] at hx hr_in
                  have : 2 * r ≠ 2 * x := by omega
                  simp [this]
              · rw [hr]
                have heven0 : ∑ x ∈ Finset.range (P.natDegree / 2 + 1),
                    P.coeff (2 * x) * (if 2 * r + 1 = 2 * x then 1 else 0) = 0 := by
                  refine Finset.sum_eq_zero fun x _ => ?_
                  have : 2 * r + 1 ≠ 2 * x := by omega
                  simp [this]
                rw [heven0, zero_add]
                by_cases hr_in : r ∈ Finset.range (P.natDegree / 2 + 1)
                · rw [Finset.sum_eq_single r]
                  · simp
                  · intro x _ hxr
                    simp [hxr.symm]
                  · intro h; exact absurd hr_in h
                · have hr_gt : P.natDegree < 2 * r + 1 := by
                    simp only [Finset.mem_range] at hr_in; omega
                  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hr_gt]
                  symm
                  refine Finset.sum_eq_zero fun x hx => ?_
                  simp only [Finset.mem_range] at hx hr_in
                  have hne : r ≠ x := by omega
                  simp [hne]
            have hα_split_eq : aeval (α ^ 2) P0 + α * aeval (α ^ 2) P1 = 0 := by
              have h1 := hα_aeval
              rw [hP_split, map_add, map_mul, aeval_comp, aeval_comp, map_pow, aeval_X] at h1
              exact h1
            have hP1_zero : aeval (α ^ 2) P1 = 0 := by
              by_contra hP1_ne
              have hα_eq : α = -(aeval (α ^ 2) P0) / (aeval (α ^ 2) P1) := by
                apply eq_div_of_mul_eq hP1_ne
                linear_combination hα_split_eq
              let Kplus : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({ζ + ζ⁻¹} : Set ℂ)
              have hα2_mem : α ^ 2 ∈ Kplus := by
                rw [hα_sq]
                have hq_mem : (2 ^ k : ℂ) ∈ Kplus := by
                  have : (2 ^ k : ℂ) = algebraMap ℚ ℂ (2 ^ k : ℚ) := by simp
                  rw [this]; exact Kplus.algebraMap_mem _
                exact Kplus.sub_mem hq_mem (IntermediateField.mem_adjoin_simple_self ℚ (ζ + ζ⁻¹))
              have haeval_mem : ∀ R : ℚ[X], aeval (α ^ 2) R ∈ Kplus := by
                intro R
                have h1 : (aeval (⟨α ^ 2, hα2_mem⟩ : Kplus) R : ℂ) = aeval (α ^ 2) R := by
                  simpa using (Polynomial.aeval_algHom_apply (IntermediateField.val Kplus)
                    (⟨α ^ 2, hα2_mem⟩ : Kplus) R).symm
                rw [← h1]
                exact (aeval (⟨α ^ 2, hα2_mem⟩ : Kplus) R).2
              have hα_mem_Kplus : α ∈ Kplus := by
                rw [hα_eq]
                exact Kplus.div_mem (Kplus.neg_mem (haeval_mem P0)) (haeval_mem P1)
              exact cyclotomic_nonsquare k d hk hd hd4 ζ hζ α hα_mem_Kplus hα_sq
            have hP0_zero : aeval (α ^ 2) P0 = 0 := by
              rw [hP1_zero, mul_zero, add_zero] at hα_split_eq
              exact hα_split_eq
            have hneg_root : aeval α (P.comp (-X)) = 0 := by
              rw [aeval_comp, map_neg, aeval_X, hP_split, map_add, map_mul, aeval_comp, aeval_comp,
                map_pow, aeval_X, neg_sq, hP0_zero, hP1_zero]
              ring
            let Qneg : ℚ[X] := C ((-1 : ℚ) ^ P.natDegree) * P.comp (-X)
            have hQneg_monic : Qneg.Monic := by
              have hCeq : Qneg = (-1 : ℚ[X]) ^ P.natDegree * P.comp (-X) := by
                simp [Qneg]
              rw [hCeq]
              exact hPmon.neg_one_pow_natDegree_mul_comp_neg_X
            have hQneg_deg : Qneg.natDegree = P.natDegree := by
              have h1 : (-1 : ℚ) ^ P.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
              rw [Polynomial.natDegree_C_mul h1, Polynomial.natDegree_comp,
                Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
            have hP_dvd_Qneg : P ∣ Qneg := by
              have h1 : P ∣ P.comp (-X) := by
                have h2 := minpoly.dvd ℚ α hneg_root
                rwa [hmin_eq] at h2
              exact dvd_mul_of_dvd_right h1 _
            have hQneg_eq : Qneg = P :=
              (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hPmon hQneg_monic hP_dvd_Qneg
                (le_of_eq hQneg_deg))
            have hroots_sym : (P.map (algebraMap ℚ ℂ)).roots.map (fun x => -x) =
                (P.map (algebraMap ℚ ℂ)).roots := by
              have hmap : (P.map (algebraMap ℚ ℂ)).comp (-X) =
                  C ((-1 : ℂ) ^ P.natDegree) * (P.map (algebraMap ℚ ℂ)) := by
                have hmul : C ((-1 : ℚ) ^ P.natDegree) * Qneg = P.comp (-X) := by
                  simp only [Qneg, ← mul_assoc, ← map_mul, ← mul_pow]
                  norm_num
                have h1 : P.comp (-X) = C ((-1 : ℚ) ^ P.natDegree) * P :=
                  hmul.symm.trans (by rw [hQneg_eq])
                have h2 := congrArg (Polynomial.map (algebraMap ℚ ℂ)) h1
                simpa [Polynomial.map_comp] using h2
              rw [← Polynomial.roots_comp_neg_X, hmap,
                Polynomial.roots_C_mul _ (pow_ne_zero _ (by norm_num))]
            have hsum1 : (P.map (algebraMap ℚ ℂ)).roots.sum = 0 := by
              have hneg : (P.map (algebraMap ℚ ℂ)).roots.sum =
                  -((P.map (algebraMap ℚ ℂ)).roots.sum) := by
                conv_lhs => rw [← hroots_sym]
                simpa using (Multiset.sum_map_neg (m := (P.map (algebraMap ℚ ℂ)).roots) (f := id))
              exact CharZero.eq_neg_self_iff.mp hneg
            have hsum3 : ((P.map (algebraMap ℚ ℂ)).roots.map
                (fun β => (2 ^ k : ℂ) * β - β ^ 3)).sum = 0 := by
              have hneg : ((P.map (algebraMap ℚ ℂ)).roots.map
                  (fun β => (2 ^ k : ℂ) * β - β ^ 3)).sum =
                  -(((P.map (algebraMap ℚ ℂ)).roots.map
                    (fun β => (2 ^ k : ℂ) * β - β ^ 3)).sum) := by
                conv_lhs => rw [← hroots_sym, Multiset.map_map]
                have hfn : ((fun β : ℂ => (2 ^ k : ℂ) * β - β ^ 3) ∘ (fun x : ℂ => -x)) =
                    (fun β : ℂ => -((2 ^ k : ℂ) * β - β ^ 3)) := by
                  funext β; simp only [Function.comp_apply]; ring
                rw [hfn]
                exact Multiset.sum_map_neg
              exact CharZero.eq_neg_self_iff.mp hneg
            exact ⟨hsum3, fun _ => hsum1, fun _ => ⟨0, by simp [hsum1]⟩⟩
      · have hnot_unit : ¬ IsUnit P := by
          intro hu
          have := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        rw [irreducible_iff] at hirr
        push Not at hirr
        obtain ⟨A, B, hPAB, hAnu, hBnu⟩ := hirr hnot_unit
        have hAne : A ≠ 0 := by intro h; rw [h, zero_mul] at hPAB; exact hPmon.ne_zero hPAB
        have hBne : B ≠ 0 := by intro h; rw [h, mul_zero] at hPAB; exact hPmon.ne_zero hPAB
        have hAlc : A.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hAne
        have hBlc : B.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hBne
        let A' : ℚ[X] := C (A.leadingCoeff⁻¹) * A
        let B' : ℚ[X] := C (B.leadingCoeff⁻¹) * B
        have hA'mon : A'.Monic := by
          show (C A.leadingCoeff⁻¹ * A).leadingCoeff = 1
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hAlc]
        have hB'mon : B'.Monic := by
          show (C B.leadingCoeff⁻¹ * B).leadingCoeff = 1
          rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, inv_mul_cancel₀ hBlc]
        have hP_eq : P = A' * B' := by
          have hlc_prod : A.leadingCoeff * B.leadingCoeff = 1 := by
            rw [← Polynomial.leadingCoeff_mul, ← hPAB]; exact hPmon.leadingCoeff
          calc P = A * B := hPAB
            _ = C (A.leadingCoeff⁻¹ * B.leadingCoeff⁻¹) * (A * B) := by
                rw [← mul_inv, hlc_prod, inv_one, map_one, one_mul]
            _ = A' * B' := by simp only [A', B', map_mul]; ring
        have hA'deg_pos : 0 < A'.natDegree := by
          by_contra h0
          have hdeg0 : A.natDegree = 0 := by
            rw [Polynomial.natDegree_C_mul (inv_ne_zero hAlc)] at h0; omega
          exact hAnu (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_natDegree hAne ▸ by simp [hdeg0]))
        have hB'deg_pos : 0 < B'.natDegree := by
          by_contra h0
          have hdeg0 : B.natDegree = 0 := by
            rw [Polynomial.natDegree_C_mul (inv_ne_zero hBlc)] at h0; omega
          exact hBnu (Polynomial.isUnit_iff_degree_eq_zero.mpr
            (Polynomial.degree_eq_natDegree hBne ▸ by simp [hdeg0]))
        have hdeg_add : A'.natDegree + B'.natDegree = n := by
          rw [← hPdeg, hP_eq, Polynomial.natDegree_mul hA'mon.ne_zero hB'mon.ne_zero]
        have hroots_add : (P.map (algebraMap ℚ ℂ)).roots =
            (A'.map (algebraMap ℚ ℂ)).roots + (B'.map (algebraMap ℚ ℂ)).roots := by
          rw [hP_eq, Polynomial.map_mul,
            Polynomial.roots_mul (mul_ne_zero (hA'mon.map _).ne_zero (hB'mon.map _).ne_zero)]
        have hA'roots : ∀ α ∈ (A'.map (algebraMap ℚ ℂ)).roots,
            α = 0 ∨ ∃ d ≥ 1, ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧ α ^ 2 = (2 ^ k : ℂ) - (ζ + ζ⁻¹) :=
          fun α hα => hProots α (by rw [hroots_add]; exact Multiset.mem_add.mpr (Or.inl hα))
        have hB'roots : ∀ α ∈ (B'.map (algebraMap ℚ ℂ)).roots,
            α = 0 ∨ ∃ d ≥ 1, ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧ α ^ 2 = (2 ^ k : ℂ) - (ζ + ζ⁻¹) :=
          fun α hα => hProots α (by rw [hroots_add]; exact Multiset.mem_add.mpr (Or.inr hα))
        obtain ⟨hA3, hAodd, hAeven⟩ := ih A'.natDegree (by omega) A' rfl hA'mon hA'roots
        obtain ⟨hB3, hBodd, hBeven⟩ := ih B'.natDegree (by omega) B' rfl hB'mon hB'roots
        rw [hroots_add]
        refine ⟨by rw [Multiset.map_add, Multiset.sum_add, hA3, hB3, add_zero], ?_, ?_⟩
        · intro hodd
          rw [Multiset.sum_add, hAodd hodd, hBodd hodd, add_zero]
        · intro heven
          obtain ⟨m1, hm1⟩ := hAeven heven
          obtain ⟨m2, hm2⟩ := hBeven heven
          refine ⟨m1 + m2, ?_⟩
          rw [Multiset.sum_add, hm1, hm2]; push_cast; ring

private lemma perm_sum_annihilator {N : ℕ} (σ : Equiv.Perm (Fin N))
    (Z_C : Matrix (Fin N) (Fin N) ℂ)
    (hZ : ∀ i j, Z_C i j = (if σ i = j then 1 else 0) + (if σ⁻¹ i = j then 1 else 0)) :
    ∃ F : ℂ[X], aeval Z_C F = 0 ∧
      ∀ μ : ℂ, F.eval μ = 0 →
        ∃ d ≥ 1, ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧ μ = ζ + ζ⁻¹ := by
  let M : ℕ := orderOf σ
  have hM_pos : 0 < M := orderOf_pos σ
  have hσ_powM : σ ^ M = 1 := pow_orderOf_eq_one σ
  let Pσ : Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun i j => if σ i = j then 1 else 0)
  let Pσ_inv : Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun i j => if σ⁻¹ i = j then 1 else 0)
  have hZ_C_eq : Z_C = Pσ + Pσ_inv := by
    ext i j
    simp only [Pσ, Pσ_inv, Matrix.add_apply, Matrix.of_apply]
    exact hZ i j
  have hP_mul_inv : Pσ * Pσ_inv = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Pσ, Pσ_inv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · rw [if_pos rfl, one_mul, show σ⁻¹ (σ i) = i from σ.symm_apply_apply i]
    · intro l _ hl; rw [if_neg hl.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_inv_mul : Pσ_inv * Pσ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Pσ, Pσ_inv, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · rw [if_pos rfl, one_mul, show σ (σ⁻¹ i) = i from σ.apply_symm_apply i]
    · intro l _ hl; rw [if_neg hl.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hPσ_pow : ∀ r : ℕ, ∀ i j : Fin N, (Pσ ^ r) i j = if (σ ^ r) i = j then 1 else 0 := by
    intro r
    induction r with
    | zero => intro i j; simp [Matrix.one_apply]
    | succ r ih =>
      intro i j
      rw [pow_succ', Matrix.mul_apply]
      simp only [Pσ, Matrix.of_apply, ih, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, pow_succ, Equiv.Perm.mul_apply]
  have hPσ_powM : Pσ ^ M = 1 := by
    ext i j
    rw [hPσ_pow M i j, hσ_powM, Matrix.one_apply]
    rfl
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
  have hω : IsPrimitiveRoot ω M := Complex.isPrimitiveRoot_exp M (by omega)
  let G : ℂ[X] := ∏ j ∈ Finset.range M, (X - Polynomial.C (ω ^ j))
  have hG_eq : G = X ^ M - 1 := by
    have hG_mon : G.Monic := Polynomial.monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
    have hG_deg : G.natDegree = M := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
      simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hXM_mon : (X ^ M - 1 : ℂ[X]).Monic :=
      (monic_X_pow M).sub_of_left (by rw [degree_one, degree_X_pow]; exact_mod_cast hM_pos)
    have hXM_deg : (X ^ M - 1 : ℂ[X]).natDegree = M := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow M
      · rw [natDegree_one, natDegree_X_pow]; exact hM_pos
    have hG_dvd : G ∣ X ^ M - 1 := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i hi j hj hij
        have hne : ω ^ i ≠ ω ^ j := fun h =>
          hij (hω.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) h)
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne))
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
          pow_mul, hω.pow_eq_one, one_pow, sub_self]
    exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hG_mon hXM_mon hG_dvd (by omega)).symm
  let F : ℂ[X] := ∏ j ∈ Finset.range M, (X - Polynomial.C (ω ^ j + (ω ^ j)⁻¹))
  have hprod_range : ∀ (m : ℕ) (f : ℕ → ℂ[X]),
      ∏ j ∈ Finset.range m, f j = ((List.range m).map f).prod := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, List.range_succ, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton, ih]
  have hmap_lin : ∀ (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ),
      aeval A (X - Polynomial.C c) = A - c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    intro A c
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have hF_ann : aeval Z_C F = 0 := by
    have hfactor : ∀ l : List ℕ, ∃ A : Matrix (Fin N) (Fin N) ℂ,
        A * Pσ = Pσ * A ∧ A * Pσ_inv = Pσ_inv * A ∧
        (l.map (fun j => Z_C - (ω ^ j + (ω ^ j)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod =
        A * (l.map (fun j => Pσ - (ω ^ j) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod := by
      intro l
      induction l with
      | nil => exact ⟨1, by simp, by simp, by simp⟩
      | cons a s ih =>
        obtain ⟨A, hA1, hA2, hAeq⟩ := ih
        let B : Matrix (Fin N) (Fin N) ℂ := 1 - (ω ^ a)⁻¹ • Pσ_inv
        let D : Matrix (Fin N) (Fin N) ℂ := Pσ - (ω ^ a) • (1 : Matrix (Fin N) (Fin N) ℂ)
        have hωa_ne : ω ^ a ≠ 0 := pow_ne_zero a (hω.ne_zero (by omega))
        have hBD : Z_C - (ω ^ a + (ω ^ a)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ) = B * D := by
          simp only [B, D, hZ_C_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
            Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hP_inv_mul, smul_sub, smul_smul,
            mul_inv_cancel₀ hωa_ne, one_smul, add_smul]
          abel
        have hAD : A * D = D * A := by
          simp only [D, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.one_mul, hA1]
        have hBP : B * Pσ = Pσ * B := by
          simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.one_mul, hP_inv_mul, hP_mul_inv]
        have hBPi : B * Pσ_inv = Pσ_inv * B := by
          simp only [B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.one_mul]
        refine ⟨B * A, ?_, ?_, ?_⟩
        · rw [Matrix.mul_assoc, hA1, ← Matrix.mul_assoc, hBP, Matrix.mul_assoc]
        · rw [Matrix.mul_assoc, hA2, ← Matrix.mul_assoc, hBPi, Matrix.mul_assoc]
        · simp only [List.map_cons, List.prod_cons, hAeq, hBD]
          calc (B * D) * (A * (s.map (fun j => Pσ - ω ^ j • 1)).prod)
              = B * ((D * A) * (s.map (fun j => Pσ - ω ^ j • 1)).prod) := by
                  simp only [Matrix.mul_assoc]
            _ = B * ((A * D) * (s.map (fun j => Pσ - ω ^ j • 1)).prod) := by rw [← hAD]
            _ = (B * A) * (D * (s.map (fun j => Pσ - ω ^ j • 1)).prod) := by
                  simp only [Matrix.mul_assoc]
    obtain ⟨A, _, _, hAeq⟩ := hfactor (List.range M)
    have hF_eval : aeval Z_C F =
        ((List.range M).map (fun j => Z_C - (ω ^ j + (ω ^ j)⁻¹) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod := by
      rw [show F = ∏ j ∈ Finset.range M, (X - Polynomial.C (ω ^ j + (ω ^ j)⁻¹)) from rfl,
        hprod_range, map_list_prod, List.map_map]
      congr 1; refine List.map_congr_left fun j _ => hmap_lin Z_C _
    have hG_eval : ((List.range M).map (fun j => Pσ - (ω ^ j) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod = 0 := by
      have h1 : aeval Pσ G =
          ((List.range M).map (fun j => Pσ - (ω ^ j) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod := by
        rw [show G = ∏ j ∈ Finset.range M, (X - Polynomial.C (ω ^ j)) from rfl,
          hprod_range, map_list_prod, List.map_map]
        congr 1; refine List.map_congr_left fun j _ => hmap_lin Pσ _
      rw [← h1, hG_eq, map_sub, map_pow, aeval_X, map_one, hPσ_powM, sub_self]
    rw [hF_eval, hAeq, hG_eval, Matrix.mul_zero]
  refine ⟨F, hF_ann, ?_⟩
  intro μ hμ
  simp only [F, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hμ
  rcases hμ with ⟨j, _, hj⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hj
  have hμ_eq : μ = ω ^ j + (ω ^ j)⁻¹ := sub_eq_zero.mp hj
  let g := Nat.gcd M j
  let d := M / g
  have hg_dvd_M : g ∣ M := Nat.gcd_dvd_left M j
  have hg_dvd_j : g ∣ j := Nat.gcd_dvd_right M j
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left j hM_pos
  have hd_pos : 1 ≤ d := Nat.div_pos (Nat.le_of_dvd hM_pos hg_dvd_M) hg_pos
  have hprim : IsPrimitiveRoot (ω ^ j) d := by
    have h1 : IsPrimitiveRoot (ω ^ g) d :=
      hω.pow hM_pos (Nat.mul_div_cancel' hg_dvd_M).symm
    have hjg : j = g * (j / g) := (Nat.mul_div_cancel' hg_dvd_j).symm
    have hcop : Nat.Coprime (j / g) d := by
      have := Nat.coprime_div_gcd_div_gcd hg_pos
      simpa only [g, d] using this.symm
    rw [hjg, pow_mul]
    exact h1.pow_of_coprime (j / g) hcop
  exact ⟨d, hd_pos, ω ^ j, hprim, hμ_eq⟩

private lemma centered_matrix_identities {N : ℕ} (q : ℚ)
    (hN_ne : (N : ℚ) ≠ 0) (hN_rat : (N : ℚ) = q ^ 2 + q + 3)
    (C_Q Z_Q : Matrix (Fin N) (Fin N) ℚ)
    (hC_sym : ∀ i j, C_Q i j = C_Q j i)
    (hZ_sym : ∀ i j, Z_Q i j = Z_Q j i)
    (hC_row : ∀ i, ∑ j, C_Q i j = q + 1)
    (hZ_row : ∀ i, ∑ j, Z_Q i j = 2)
    (hC2 : C_Q * C_Q = q • (1 : Matrix (Fin N) (Fin N) ℚ) + Matrix.of (fun _ _ => 1) - Z_Q) :
    ∃ C0 Z0 : Matrix (Fin N) (Fin N) ℚ,
      (∀ i j, C0 i j = C0 j i) ∧
      C0.trace = C_Q.trace - (q + 1) ∧
      (C0 * Z0).trace = (C_Q * Z_Q).trace - 2 * (q + 1) ∧
      C0 * Z0 = q • C0 - C0 ^ 3 ∧
      C0 * Z_Q = Z_Q * C0 ∧
      C0 * (q • (1 : Matrix (Fin N) (Fin N) ℚ) - C0 ^ 2) = C0 * Z_Q := by
  let J_Q : Matrix (Fin N) (Fin N) ℚ := Matrix.of (fun _ _ => 1)
  have hCJ : C_Q * J_Q = (q + 1) • J_Q := by
    ext i j
    simp only [Matrix.mul_apply, J_Q, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
    exact hC_row i
  have hJC : J_Q * C_Q = (q + 1) • J_Q := by
    ext i j
    simp only [Matrix.mul_apply, J_Q, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_mul,
      mul_one]
    calc ∑ l : Fin N, C_Q l j = ∑ l : Fin N, C_Q j l := Finset.sum_congr rfl fun l _ => hC_sym l j
      _ = q + 1 := hC_row j
  have hZJ : Z_Q * J_Q = (2 : ℚ) • J_Q := by
    ext i j
    simp only [Matrix.mul_apply, J_Q, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
    exact hZ_row i
  have hJZ : J_Q * Z_Q = (2 : ℚ) • J_Q := by
    ext i j
    simp only [Matrix.mul_apply, J_Q, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, one_mul,
      mul_one]
    calc ∑ l : Fin N, Z_Q l j = ∑ l : Fin N, Z_Q j l := Finset.sum_congr rfl fun l _ => hZ_sym l j
      _ = 2 := hZ_row j
  have hJJ : J_Q * J_Q = (N : ℚ) • J_Q := by
    ext i j; simp [Matrix.mul_apply, J_Q]
  let P_perp : Matrix (Fin N) (Fin N) ℚ := 1 - ((N : ℚ)⁻¹) • J_Q
  let C0 : Matrix (Fin N) (Fin N) ℚ := C_Q - ((q + 1) / (N : ℚ)) • J_Q
  let Z0 : Matrix (Fin N) (Fin N) ℚ := Z_Q - ((2 : ℚ) / (N : ℚ)) • J_Q
  have hC0_sym : ∀ i j, C0 i j = C0 j i := by
    intro i j
    simp only [C0, J_Q, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, hC_sym i j]
  have hC0J : C0 * J_Q = 0 := by
    simp only [C0, Matrix.sub_mul, Matrix.smul_mul, hCJ, hJJ, smul_smul]
    rw [div_mul_cancel₀ _ hN_ne, sub_self]
  have hJC0 : J_Q * C0 = 0 := by
    simp only [C0, Matrix.mul_sub, Matrix.mul_smul, hJC, hJJ, smul_smul]
    rw [div_mul_cancel₀ _ hN_ne, sub_self]
  have hC0P : C0 * P_perp = C0 := by
    simp only [P_perp, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hC0J, smul_zero, sub_zero]
  have hPC0 : P_perp * C0 = C0 := by
    simp only [P_perp, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJC0, smul_zero, sub_zero]
  have hC0_sq : C0 * C0 = q • P_perp - Z0 := by
    have h1 : C0 * C0 = C_Q * C_Q - ((q + 1) ^ 2 / (N : ℚ)) • J_Q := by
      simp only [C0, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        hCJ, hJC, hJJ, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J_Q, Matrix.of_apply, mul_one]
      field_simp [hN_ne]
      ring
    rw [h1, hC2]
    ext i j
    simp only [P_perp, Z0, J_Q, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, mul_one]
    field_simp [hN_ne]
    rw [hN_rat]
    ring
  have hC0Z0 : C0 * Z0 = q • C0 - C0 ^ 3 := by
    have h3 : C0 ^ 3 = q • C0 - C0 * Z0 := by
      calc C0 ^ 3 = C0 * (C0 * C0) := by rw [pow_succ', pow_two]
        _ = C0 * (q • P_perp - Z0) := by rw [hC0_sq]
        _ = q • (C0 * P_perp) - C0 * Z0 := by rw [Matrix.mul_sub, Matrix.mul_smul]
        _ = q • C0 - C0 * Z0 := by rw [hC0P]
    rw [h3]; abel
  have hZ0C0 : Z0 * C0 = q • C0 - C0 ^ 3 := by
    have h3 : C0 ^ 3 = q • C0 - Z0 * C0 := by
      calc C0 ^ 3 = (C0 * C0) * C0 := by rw [pow_succ, pow_two]
        _ = (q • P_perp - Z0) * C0 := by rw [hC0_sq]
        _ = q • (P_perp * C0) - Z0 * C0 := by rw [Matrix.sub_mul, Matrix.smul_mul]
        _ = q • C0 - Z0 * C0 := by rw [hPC0]
    rw [h3]; abel
  have hC0ZQ : C0 * Z_Q = C0 * Z0 := by
    simp only [Z0, Matrix.mul_sub, Matrix.mul_smul, hC0J, smul_zero, sub_zero]
  have hZQC0 : Z_Q * C0 = Z0 * C0 := by
    simp only [Z0, Matrix.sub_mul, Matrix.smul_mul, hJC0, smul_zero, sub_zero]
  have hcomm : C0 * Z_Q = Z_Q * C0 := by rw [hC0ZQ, hZQC0, hC0Z0, hZ0C0]
  have hstep : C0 * (q • (1 : Matrix (Fin N) (Fin N) ℚ) - C0 ^ 2) = C0 * Z_Q := by
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← pow_succ', hC0ZQ, hC0Z0]
  have htrJ : J_Q.trace = (N : ℚ) := by simp [Matrix.trace, J_Q]
  have htr_C0 : C0.trace = C_Q.trace - (q + 1) := by
    simp only [C0, Matrix.trace_sub, Matrix.trace_smul, htrJ, smul_eq_mul,
      div_mul_cancel₀ _ hN_ne]
  have htr_CZ : (C0 * Z0).trace = (C_Q * Z_Q).trace - 2 * (q + 1) := by
    have hprod : C0 * Z0 = C_Q * Z_Q - (2 * (q + 1) / (N : ℚ)) • J_Q := by
      simp only [C0, Z0, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        hCJ, hJZ, hJJ, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J_Q, Matrix.of_apply, mul_one]
      field_simp [hN_ne]
      ring
    rw [hprod, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htrJ, div_mul_cancel₀ _ hN_ne]
  exact ⟨C0, Z0, hC0_sym, htr_C0, htr_CZ, hC0Z0, hcomm, hstep⟩

private lemma hermitian_spectral_relations {N : ℕ} (q : ℂ)
    (C0 : Matrix (Fin N) (Fin N) ℚ) (hC0_sym : ∀ i j, C0 i j = C0 j i)
    (Z_C : Matrix (Fin N) (Fin N) ℂ) (F : ℂ[X])
    (hcomm : C0.map (algebraMap ℚ ℂ) * Z_C = Z_C * C0.map (algebraMap ℚ ℂ))
    (hstep : C0.map (algebraMap ℚ ℂ) *
        (q • (1 : Matrix (Fin N) (Fin N) ℂ) - (C0.map (algebraMap ℚ ℂ)) ^ 2) =
        C0.map (algebraMap ℚ ℂ) * Z_C)
    (hF_ann : aeval Z_C F = 0) :
    (C0.map (algebraMap ℚ ℂ)).trace = (C0.charpoly.map (algebraMap ℚ ℂ)).roots.sum ∧
    (q • C0.map (algebraMap ℚ ℂ) - (C0.map (algebraMap ℚ ℂ)) ^ 3).trace =
      ((C0.charpoly.map (algebraMap ℚ ℂ)).roots.map (fun α => q * α - α ^ 3)).sum ∧
    ∀ α ∈ (C0.charpoly.map (algebraMap ℚ ℂ)).roots, α = 0 ∨ F.eval (q - α ^ 2) = 0 := by
  let C0_C : Matrix (Fin N) (Fin N) ℂ := C0.map (algebraMap ℚ ℂ)
  have hC0_pow_C : ∀ m : ℕ,
      C0_C * (q • (1 : Matrix (Fin N) (Fin N) ℂ) - C0_C ^ 2) ^ m = C0_C * Z_C ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc C0_C * (q • (1 : Matrix (Fin N) (Fin N) ℂ) - C0_C ^ 2) ^ (m + 1)
          = (C0_C * (q • 1 - C0_C ^ 2)) * (q • 1 - C0_C ^ 2) ^ m := by
              rw [pow_succ', Matrix.mul_assoc]
        _ = (C0_C * Z_C) * (q • 1 - C0_C ^ 2) ^ m := by rw [hstep]
        _ = Z_C * (C0_C * (q • 1 - C0_C ^ 2) ^ m) := by rw [hcomm, Matrix.mul_assoc]
        _ = Z_C * (C0_C * Z_C ^ m) := by rw [ih]
        _ = (C0_C * Z_C) * Z_C ^ m := by rw [← Matrix.mul_assoc, ← hcomm]
        _ = C0_C * Z_C ^ (m + 1) := by rw [Matrix.mul_assoc, ← pow_succ']
  have hC0_ann : C0_C * aeval (q • (1 : Matrix (Fin N) (Fin N) ℂ) - C0_C ^ 2) F = 0 := by
    have hpoly : C0_C * aeval (q • (1 : Matrix (Fin N) (Fin N) ℂ) - C0_C ^ 2) F =
        C0_C * aeval Z_C F := by
      rw [aeval_def, aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hC0_pow_C m]
    rw [hpoly, hF_ann, Matrix.mul_zero]
  have hC0_herm : C0_C.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, C0_C, Matrix.map_apply, eq_ratCast, Complex.star_def,
      map_ratCast, hC0_sym j i]
  have hcp_map : C0.charpoly.map (algebraMap ℚ ℂ) = C0_C.charpoly :=
    (Matrix.charpoly_map C0 (algebraMap ℚ ℂ)).symm
  have htr_C0 : C0_C.trace = (C0.charpoly.map (algebraMap ℚ ℂ)).roots.sum := by
    rw [hcp_map]
    exact Matrix.trace_eq_sum_roots_charpoly_of_splits hC0_herm.splits_charpoly
  have htr_cube : (q • C0_C - C0_C ^ 3).trace =
      ((C0.charpoly.map (algebraMap ℚ ℂ)).roots.map (fun α => q * α - α ^ 3)).sum := by
    let U : Matrix.unitaryGroup (Fin N) ℂ := hC0_herm.eigenvectorUnitary
    let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (RCLike.ofReal ∘ hC0_herm.eigenvalues)
    have hC0_pow3 : C0_C ^ 3 =
        (U : Matrix (Fin N) (Fin N) ℂ) * (D ^ 3) * star (U : Matrix (Fin N) (Fin N) ℂ) := by
      have h1 : C0_C ^ 3 = Unitary.conjStarAlgAut ℂ _ U (D ^ 3) := by
        rw [map_pow]; exact congrArg (· ^ 3) hC0_herm.spectral_theorem
      simpa only [Unitary.conjStarAlgAut_apply] using h1
    have htr_C03 : (C0_C ^ 3).trace = ∑ i : Fin N, (hC0_herm.eigenvalues i : ℂ) ^ 3 := by
      rw [hC0_pow3, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
        Matrix.one_mul]
      have hD3 : D ^ 3 = Matrix.diagonal (fun i => (hC0_herm.eigenvalues i : ℂ) ^ 3) := by
        rw [pow_succ, pow_two, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        change (hC0_herm.eigenvalues i : ℂ) * (hC0_herm.eigenvalues i : ℂ) *
          (hC0_herm.eigenvalues i : ℂ) = (hC0_herm.eigenvalues i : ℂ) ^ 3
        ring
      rw [hD3, Matrix.trace_diagonal]
    rw [Matrix.trace_sub, Matrix.trace_smul, hC0_herm.trace_eq_sum_eigenvalues, htr_C03,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
      hcp_map, hC0_herm.roots_charpoly_eq_eigenvalues, Multiset.map_map,
      Finset.sum_eq_multiset_sum]
    rfl
  refine ⟨htr_C0, htr_cube, ?_⟩
  intro α hα
  rw [hcp_map, hC0_herm.roots_charpoly_eq_eigenvalues] at hα
  rcases Multiset.mem_map.mp hα with ⟨i, _, rfl⟩
  let μ : ℂ := (hC0_herm.eigenvalues i : ℂ)
  let v : Fin N → ℂ := ⇑(hC0_herm.eigenvectorBasis i)
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 <| hC0_herm.eigenvectorBasis.orthonormal.ne_zero i
  have hv_eig : C0_C *ᵥ v = μ • v := by
    simpa [μ, v, RCLike.real_smul_eq_coe_smul] using hC0_herm.mulVec_eigenvectorBasis i
  have hv_pow : ∀ m : ℕ, (C0_C ^ m) *ᵥ v = (μ ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul,
        mul_comm, ← pow_succ']
  have hv_quad : (q • (1 : Matrix (Fin N) (Fin N) ℂ) - C0_C ^ 2) *ᵥ v = (q - μ ^ 2) • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_pow 2, sub_smul]
  have hv_quad_pow : ∀ m : ℕ,
      ((q • (1 : Matrix (Fin N) (Fin N) ℂ) - C0_C ^ 2) ^ m) *ᵥ v = ((q - μ ^ 2) ^ m) • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_quad, smul_smul,
        mul_comm, ← pow_succ']
  have hv_F : (aeval (q • (1 : Matrix (Fin N) (Fin N) ℂ) - C0_C ^ 2) F) *ᵥ v =
      (F.eval (q - μ ^ 2)) • v := by
    rw [aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
      Matrix.sum_mulVec, Finset.sum_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
      hv_quad_pow m, smul_smul]
  have hv_zero : (μ * F.eval (q - μ ^ 2)) • v = 0 := by
    have h1 := congrArg (fun M => M *ᵥ v) hC0_ann
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, hv_F, Matrix.mulVec_smul, hv_eig,
      smul_smul, mul_comm] at h1
    exact h1
  exact mul_eq_zero.mp ((smul_eq_zero.mp hv_zero).resolve_right hv_ne)

theorem cyclotomic_nonsquare_trace (k : ℕ) (hk : 4 ≤ k)
    (C : Matrix (Fin ((2 ^ k) ^ 2 + 2 ^ k + 3)) (Fin ((2 ^ k) ^ 2 + 2 ^ k + 3)) ℤ)
    (h01 : ∀ i j, C i j = 0 ∨ C i j = 1)
    (hsym : ∀ i j, C i j = C j i)
    (hrow : ∀ i, ∑ j, C i j = (2 ^ k : ℤ) + 1)
    (hcodeg : ∀ i j, i ≠ j → (C * C) i j ≤ 1) :
    (2 ^ k : ℤ) + 1 ≤ ∑ i, C i i := by
  let q : ℤ := 2 ^ k
  let N : ℕ := (2 ^ k) ^ 2 + 2 ^ k + 3
  let J : Matrix (Fin N) (Fin N) ℤ := Matrix.of (fun _ _ => 1)
  let Z : Matrix (Fin N) (Fin N) ℤ := q • (1 : Matrix (Fin N) (Fin N) ℤ) + J - C * C
  obtain ⟨_, hZ_diag, hZ_01, hZ_sym, hZ_row, hineq⟩ :=
    parity_trace_ineq k (by omega) C h01 hsym hrow hcodeg
  obtain ⟨σ, _, _, hZ_perm⟩ := orient_two_regular Z hZ_01 hZ_sym hZ_diag hZ_row
  let C_Q : Matrix (Fin N) (Fin N) ℚ := C.map (algebraMap ℤ ℚ)
  let Z_Q : Matrix (Fin N) (Fin N) ℚ := Z.map (algebraMap ℤ ℚ)
  have hN_ne : (N : ℚ) ≠ 0 := by positivity
  have hN_rat : (N : ℚ) = (q : ℚ) ^ 2 + (q : ℚ) + 3 := by
    simp only [N, q]; push_cast; ring
  have hC_sym_Q : ∀ i j, C_Q i j = C_Q j i := fun i j => by
    simp only [C_Q, Matrix.map_apply, hsym i j]
  have hZ_sym_Q : ∀ i j, Z_Q i j = Z_Q j i := fun i j => by
    simp only [Z_Q, Matrix.map_apply]
    exact congrArg (algebraMap ℤ ℚ) (hZ_sym i j)
  have hC_row_Q : ∀ i, ∑ j, C_Q i j = (q : ℚ) + 1 := fun i => by
    have h := congrArg (algebraMap ℤ ℚ) (hrow i)
    simpa [C_Q, q] using h
  have hZ_row_Q : ∀ i, ∑ j, Z_Q i j = 2 := fun i => by
    have h := congrArg (Int.cast (R := ℚ)) (hZ_row i)
    simpa only [Z_Q, Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_ofNat] using h
  have hC2_Q : C_Q * C_Q = (q : ℚ) • (1 : Matrix (Fin N) (Fin N) ℚ) +
      Matrix.of (fun _ _ => 1) - Z_Q := by
    ext i j
    have hZ_ij : (C * C) i j = (if i = j then q else 0) + 1 - Z i j := by
      have : Z i j = (if i = j then q else 0) + 1 - (C * C) i j := by
        simp only [Z, J, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
          Matrix.of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      omega
    have h := congrArg (Int.cast (R := ℚ)) hZ_ij
    simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_add,
      Int.cast_ite, Int.cast_zero, Int.cast_one] at h
    simp only [C_Q, Z_Q, Matrix.mul_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, eq_intCast]
    exact h
  obtain ⟨C0, Z0, hC0_sym, htr_C0_Q, htr_CZ_Q, hC0Z0, hC0_comm_Z, hC0_step⟩ :=
    centered_matrix_identities (q : ℚ) hN_ne hN_rat C_Q Z_Q hC_sym_Q hZ_sym_Q
      hC_row_Q hZ_row_Q hC2_Q
  let Z_C : Matrix (Fin N) (Fin N) ℂ := Z_Q.map (algebraMap ℚ ℂ)
  have hZ_C_perm : ∀ i j, Z_C i j = (if σ i = j then 1 else 0) + (if σ⁻¹ i = j then 1 else 0) := by
    intro i j
    simp only [Z_C, Z_Q, Matrix.map_apply, eq_ratCast, eq_intCast]
    have h := congrArg (Int.cast (R := ℂ)) (hZ_perm i j)
    simpa using h
  obtain ⟨F, hF_ann, hF_roots⟩ := perm_sum_annihilator σ Z_C hZ_C_perm
  let φ : Matrix (Fin N) (Fin N) ℚ →+* Matrix (Fin N) (Fin N) ℂ :=
    RingHom.mapMatrix (algebraMap ℚ ℂ)
  have hφ_smul : ∀ (r : ℚ) (A : Matrix (Fin N) (Fin N) ℚ), φ (r • A) = (r : ℂ) • φ A := by
    intro r A; ext i j; simp [φ]
  have hcomm_C : C0.map (algebraMap ℚ ℂ) * Z_C = Z_C * C0.map (algebraMap ℚ ℂ) := by
    have h := congrArg φ hC0_comm_Z
    simpa [φ, Z_C] using h
  have hstep_C : C0.map (algebraMap ℚ ℂ) *
      ((q : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - (C0.map (algebraMap ℚ ℂ)) ^ 2) =
      C0.map (algebraMap ℚ ℂ) * Z_C := by
    have h := congrArg φ hC0_step
    rw [map_mul, map_mul, map_sub, hφ_smul, map_one, map_pow] at h
    simpa [φ, Z_C] using h
  obtain ⟨htr_C0, htr_cube_eq, hroots_F⟩ :=
    hermitian_spectral_relations (q : ℂ) C0 hC0_sym Z_C F hcomm_C hstep_C hF_ann
  have hqC : (q : ℂ) = (2 ^ k : ℂ) := by simp [q]
  have hroots_cond : ∀ α ∈ (C0.charpoly.map (algebraMap ℚ ℂ)).roots,
      α = 0 ∨ ∃ d ≥ 1, ∃ ζ : ℂ, IsPrimitiveRoot ζ d ∧ α ^ 2 = (2 ^ k : ℂ) - (ζ + ζ⁻¹) := by
    intro α hα
    rcases hroots_F α hα with rfl | hF0
    · exact Or.inl rfl
    · right
      obtain ⟨d, hd, ζ, hζ, hμ⟩ := hF_roots ((q : ℂ) - α ^ 2) hF0
      exact ⟨d, hd, ζ, hζ, by linear_combination -hμ + hqC⟩
  obtain ⟨hsum3, hsum1_odd, hsum1_even⟩ :=
    poly_roots_sum_and_cube k hk C0.charpoly.natDegree C0.charpoly rfl C0.charpoly_monic hroots_cond
  have htr_cube : ((q : ℂ) • C0.map (algebraMap ℚ ℂ) - (C0.map (algebraMap ℚ ℂ)) ^ 3).trace = 0 := by
    rw [htr_cube_eq, hqC]
    exact hsum3
  have htr_CZ : ∑ i : Fin N, (C * Z) i i = 2 * (q + 1) := by
    have h0 : ((C0 * Z0).trace : ℂ) = 0 := by
      have h1 : φ (C0 * Z0) = (q : ℂ) • C0.map (algebraMap ℚ ℂ) - (C0.map (algebraMap ℚ ℂ)) ^ 3 := by
        rw [hC0Z0, map_sub, hφ_smul, map_pow]
        rfl
      have h2 := congrArg Matrix.trace h1
      rw [htr_cube] at h2
      have h3 : (φ (C0 * Z0)).trace = ((C0 * Z0).trace : ℂ) := by
        simp only [φ, RingHom.mapMatrix_apply, Matrix.trace, Matrix.diag_apply, Matrix.map_apply,
          eq_ratCast, Rat.cast_sum]
      rwa [h3] at h2
    have hQ0 : (C0 * Z0).trace = 0 := by exact_mod_cast h0
    rw [htr_CZ_Q] at hQ0
    have hCQZQ : (C_Q * Z_Q).trace = 2 * ((q : ℚ) + 1) := sub_eq_zero.mp hQ0
    have htr_eq : (C_Q * Z_Q).trace = ((∑ i : Fin N, (C * Z) i i : ℤ) : ℚ) := by
      simp [Matrix.trace, C_Q, Z_Q, Matrix.mul_apply]
    rw [htr_eq] at hCQZQ
    exact_mod_cast hCQZQ
  have htr_C_ge : q - 1 ≤ ∑ i : Fin N, C i i := by
    rw [htr_CZ] at hineq
    have hN_int : (N : ℤ) = q ^ 2 + q + 3 := by
      simp only [N, q]; push_cast; ring
    rw [hN_int] at hineq
    have hq_pos : 0 < q + 1 := by
      have : (0 : ℤ) < 2 ^ k := pow_pos (by decide) k
      dsimp only [q]; omega
    nlinarith only [hineq, hq_pos]
  have htr_C0_eq : (C0.map (algebraMap ℚ ℂ)).trace = (((∑ i : Fin N, C i i : ℤ) - (q + 1) : ℤ) : ℂ) := by
    have htrC : C_Q.trace = ((∑ i : Fin N, C i i : ℤ) : ℚ) := by
      simp [Matrix.trace, C_Q]
    have hmap : (C0.map (algebraMap ℚ ℂ)).trace = (C0.trace : ℂ) := by
      simp [Matrix.trace]
    rw [hmap, htr_C0_Q, htrC]; push_cast; ring
  rcases Nat.even_or_odd k with heven | hodd
  · obtain ⟨m, hm⟩ := hsum1_even heven
    rw [← htr_C0, htr_C0_eq] at hm
    have hint : (∑ i : Fin N, C i i) - (q + 1) = m * (2 ^ (k / 2) : ℤ) := by
      exact_mod_cast hm
    have hpow4 : (4 : ℤ) ≤ (2 ^ (k / 2) : ℤ) := by
      have h2 : 2 ≤ k / 2 := by omega
      have hnat : 4 ≤ 2 ^ (k / 2) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by omega) h2
      exact_mod_cast hnat
    have hm_nonneg : 0 ≤ m := by
      by_contra hneg
      have hm_le : m ≤ -1 := by omega
      nlinarith only [hint, hpow4, hm_le, htr_C_ge]
    have hprod_nonneg : 0 ≤ m * (2 ^ (k / 2) : ℤ) :=
      mul_nonneg hm_nonneg (by omega)
    show q + 1 ≤ ∑ i : Fin N, C i i
    linarith only [hint, hprod_nonneg]
  · have h0 := hsum1_odd hodd
    rw [← htr_C0, htr_C0_eq] at h0
    have hint : (∑ i : Fin N, C i i) - (q + 1) = 0 := by exact_mod_cast h0
    show q + 1 ≤ ∑ i : Fin N, C i i
    linarith only [hint]

/- Section 5: Graph-completion corollary -/

theorem no_graph_completion (k : ℕ) (hk : 4 ≤ k)
    (F : SimpleGraph (Fin ((2 ^ k) ^ 2 + 2 ^ k + 2))) [DecidableRel F.Adj]
    (hedge : 2 ^ k * (2 ^ k + 1) ^ 2 + 4 ≤ 2 * F.edgeFinset.card)
    (C : Matrix (Fin ((2 ^ k) ^ 2 + 2 ^ k + 3)) (Fin ((2 ^ k) ^ 2 + 2 ^ k + 3)) ℤ)
    (h01 : ∀ i j, C i j = 0 ∨ C i j = 1)
    (hsym : ∀ i j, C i j = C j i)
    (hrow : ∀ i, ∑ j, C i j = (2 ^ k : ℤ) + 1)
    (hcodeg : ∀ i j, i ≠ j → (C * C) i j ≤ 1)
    (hlast : C (Fin.last ((2 ^ k) ^ 2 + 2 ^ k + 2)) (Fin.last ((2 ^ k) ^ 2 + 2 ^ k + 2)) = 1)
    (hF : ∀ i j : Fin ((2 ^ k) ^ 2 + 2 ^ k + 2), i ≠ j →
      C (Fin.castSucc i) (Fin.castSucc j) = if F.Adj i j then 1 else 0) :
    False := by
  let q : ℤ := 2 ^ k
  let n : ℕ := (2 ^ k) ^ 2 + 2 ^ k + 2
  have htr_ge : q + 1 ≤ ∑ i : Fin (n + 1), C i i :=
    cyclotomic_nonsquare_trace k hk C h01 hsym hrow hcodeg
  have htotal : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), C i j = ((n + 1 : ℕ) : ℤ) * (q + 1) := by
    calc ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), C i j
        = ∑ _i : Fin (n + 1), (q + 1) := Finset.sum_congr rfl fun i _ => hrow i
      _ = ((n + 1 : ℕ) : ℤ) * (q + 1) := by simp
  have hlast_row : ∑ j : Fin n, C (Fin.last n) (Fin.castSucc j) = q := by
    have h : ∑ j : Fin (n + 1), C (Fin.last n) j = q + 1 := hrow (Fin.last n)
    rw [Fin.sum_univ_castSucc, hlast] at h
    linarith
  have hlast_col : ∑ i : Fin n, C (Fin.castSucc i) (Fin.last n) = q := by
    calc ∑ i : Fin n, C (Fin.castSucc i) (Fin.last n)
        = ∑ i : Fin n, C (Fin.last n) (Fin.castSucc i) :=
            Finset.sum_congr rfl fun i _ => hsym _ _
      _ = q := hlast_row
  have hblock_F : ∑ i : Fin n, ∑ j : Fin n, C (Fin.castSucc i) (Fin.castSucc j) =
      (∑ i : Fin n, C (Fin.castSucc i) (Fin.castSucc i)) + (2 * F.edgeFinset.card : ℤ) := by
    have hdeg_sum : ∑ i : Fin n, ∑ j : Fin n, (if F.Adj i j then (1 : ℤ) else 0) =
        (2 * F.edgeFinset.card : ℤ) := by
      have h1 : ∀ i : Fin n, ∑ j : Fin n, (if F.Adj i j then (1 : ℤ) else 0) =
          (F.degree i : ℤ) := by
        intro i
        rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_boole]
        congr 2
        ext j
        simp [SimpleGraph.mem_neighborFinset]
      simp_rw [h1, ← Nat.cast_sum, SimpleGraph.sum_degrees_eq_twice_card_edges]
      push_cast; rfl
    rw [← hdeg_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdiag : ∑ j : Fin n, (if i = j then C (Fin.castSucc i) (Fin.castSucc i) else 0) =
        C (Fin.castSucc i) (Fin.castSucc i) := by simp
    rw [← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, hF i j hij]
  have hsplit : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), C i j =
      (∑ i : Fin (n + 1), C i i) + 2 * q + (2 * F.edgeFinset.card : ℤ) := by
    rw [Fin.sum_univ_castSucc]
    have h1 : ∑ i : Fin n, ∑ j : Fin (n + 1), C (Fin.castSucc i) j =
        (∑ i : Fin n, ∑ j : Fin n, C (Fin.castSucc i) (Fin.castSucc j)) +
        ∑ i : Fin n, C (Fin.castSucc i) (Fin.last n) := by
      simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
    have h2 : ∑ j : Fin (n + 1), C (Fin.last n) j = q + 1 := hrow (Fin.last n)
    have htr_split : ∑ i : Fin (n + 1), C i i =
        (∑ i : Fin n, C (Fin.castSucc i) (Fin.castSucc i)) + 1 := by
      rw [Fin.sum_univ_castSucc, hlast]
    rw [h1, h2, hlast_col, hblock_F]
    linarith
  have hedge_int : q * (q + 1) ^ 2 + 4 ≤ (2 * F.edgeFinset.card : ℤ) := by
    have : ((2 ^ k * (2 ^ k + 1) ^ 2 + 4 : ℕ) : ℤ) ≤ ((2 * F.edgeFinset.card : ℕ) : ℤ) := by
      exact_mod_cast hedge
    simpa [q] using this
  have hn_int : ((n + 1 : ℕ) : ℤ) = q ^ 2 + q + 3 := by
    simp only [n, q]; push_cast; ring
  rw [hn_int] at htotal
  nlinarith only [htr_ge, htotal, hsplit, hedge_int]

end cyclotomic

private lemma le_of_pow_quad_le {a b : ℕ} (h : (2 ^ a) ^ 2 + 2 ^ a + 2 < (2 ^ b) ^ 2 + 2 ^ b + 1) :
    a ≤ b := by
  by_contra hlt
  have hba : b ≤ a := by omega
  have hp : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hba
  have hsq : (2 ^ b) ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left hp 2
  omega

theorem main : H1 → H2 → H3 → type_of% @Erdos60.erdos_60.variants.two_copies := by
  intro h1 h2 h3
  obtain ⟨K1, hK1⟩ := h1
  obtain ⟨K2, hK2⟩ := h2
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp h3
  let m1 := max 4 K1
  let m2 := max 4 K2
  let N0 := max N3 (max ((2 ^ m1) ^ 2 + 2 ^ m1 + 2) ((2 ^ m2) ^ 2 + 2 ^ m2 + 2)) + 1
  refine two_copies_of_extremal_paths (Filter.eventually_atTop.mpr ⟨N0, ?_⟩)
  intro n hn F hdecF hfree hcard u v huv hnot
  by_cases hc1 : ∃ k : ℕ, n = (2 ^ k) ^ 2 + 2 ^ k + 1
  · obtain ⟨k, rfl⟩ := hc1
    have hlt : (2 ^ m1) ^ 2 + 2 ^ m1 + 2 < (2 ^ k) ^ 2 + 2 ^ k + 1 := by omega
    have hk : K1 ≤ k := le_trans (le_max_right 4 K1) (le_of_pow_quad_le hlt)
    exact hK1 k hk F hfree hcard u v huv hnot
  · by_cases hc2 : ∃ k : ℕ, n = (2 ^ k) ^ 2 + 2 ^ k + 2
    · obtain ⟨k, rfl⟩ := hc2
      have hlt : (2 ^ m2) ^ 2 + 2 ^ m2 + 2 < (2 ^ k) ^ 2 + 2 ^ k + 2 := by omega
      have hmk : m2 ≤ k := by
        by_contra hba
        have hp : 2 ^ k ≤ 2 ^ m2 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hsq : (2 ^ k) ^ 2 ≤ (2 ^ m2) ^ 2 := Nat.pow_le_pow_left hp 2
        omega
      have hk4 : 4 ≤ k := le_trans (le_max_left 4 K2) hmk
      have hedge : 2 ^ k * (2 ^ k + 1) ^ 2 + 4 ≤ 2 * F.edgeFinset.card := by
        rw [hcard]
        exact polarity_plus_one_lower k (by omega)
      refine hK2 k hmk F hfree hcard hedge ?_ ?_ ?_ u v huv hnot
      · rintro ⟨C, h01, hsym, hrow, hcodeg, hlast, hF⟩
        exact no_graph_completion k hk4 F hedge C h01 hsym hrow hcodeg hlast hF
      · rintro ⟨hdeg, hS, htri⟩
        exact direct_parity_kill k hk4 F hfree hdeg hS htri
      · intro l η τ hτ B hB hP hbig
        exact (hub_forcing_Pl (2 ^ k) F hfree l η τ hτ B hB hP).2 hbig
    · push Not at hc1 hc2
      exact hN3 n (by omega) hc1 hc2 F hfree hcard u v huv hnot

end OMA.R_Erdos60_erdos_60_variants_two_copies_R3
