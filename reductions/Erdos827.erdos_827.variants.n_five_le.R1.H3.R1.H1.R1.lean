import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R1.H1
-- Credit: DavidZag
-- Reused code: counting, shadow budget, fan hyperbola, and fixed-chord geometry adapted from
-- upstream n_five_le reductions (@Genbox #1550, @ivillar #4882, Marcus Buffett #4926, @lettucrisp,
-- and R2 / R1.H3.R1).

/-! # Erdos 827 K4-block leaf: global hyperbola bounds, bipartite chord deficit, 3-edge fan paths, and second-dense-radius split

For the monochromatic K4 block case `n_five_le.R1.H3.R1.H1`, we discharge the single-dense-radius
regime via the global counting + fan-hyperbola bound `288600 <= E1` (since at most one dense radius
per vertex caps `E1 <= 37 * 7794 = 288378`), derive `Def' <= 13320`, `E1 + 18 * Def' <= 803862`,
396 outside pairs avoiding `r` at all four vertices of `K`, the universal bipartite chord-deficit
bound, and the 3-edge fan path / parallelogram dichotomy, then split on whether a second dense
radius occurs inside `K` (`H1`) or strictly outside `K` (`H2`). -/

namespace OMA.R1H3R1H1R1.Overlap
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma exchange {β γ : Type*} (S : Finset β) (T : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, (T.filter (R a)).card) = ∑ b ∈ T, (S.filter fun a => R a b).card := by
  simp only [card_filter]
  exact sum_comm

lemma restrict_below (X d : Finset α) (sub : d⊆X) (k : ℕ) :
    ((X.powersetCard k).filter (· ⊆ d)) = d.powersetCard k := by
  ext z
  simp only [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨h.1.trans sub,h.2⟩,h.1⟩⟩

lemma choose_sum {β γ : Type*} (S : Finset β) (D : Finset γ) (R : β → γ → Prop) [∀ a b, Decidable (R a b)] :
    (∑ a ∈ S, ((D.filter (R a)).card).choose 2) =
    ∑ Q ∈ D.powersetCard 2, (S.filter fun a => ∀ d ∈ Q, R a d).card := by
  have one (a : β) : (D.filter (R a)).powersetCard 2 =
      (D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d) := by
    ext Q
    simp only [mem_filter,mem_powersetCard]
    constructor
    · intro h
      exact ⟨⟨h.1.trans (filter_subset _ _),h.2⟩,fun d hd => (mem_filter.mp (h.1 hd)).2⟩
    · rintro ⟨⟨sub,sz⟩,rel⟩
      exact ⟨fun d hd => mem_filter.mpr ⟨sub hd,rel d hd⟩,sz⟩
  calc _ = ∑ a ∈ S, ((D.powersetCard 2).filter (fun Q => ∀ d ∈ Q, R a d)).card :=
         sum_congr rfl fun a _ => (card_powersetCard 2 (D.filter (R a))).symm.trans (congrArg Finset.card (one a))
       _ = _ := exchange _ _ _

lemma pair_shadow (X : Finset α) (D : Finset (Finset α)) (hd : D ⊆ X.powersetCard 4) :
    (∑ B ∈ X.powersetCard 3, ((D.filter (B ⊆ ·)).card).choose 2) ≤
    ∑ Y ∈ X.powersetCard 5, ((D.filter (· ⊆ Y)).card).choose 2 := by
  rw [choose_sum (X.powersetCard 3) D (fun B d => B⊆d),
      choose_sum (X.powersetCard 5) D (fun Y d => d⊆Y)]
  apply sum_le_sum
  intro Q hQ
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hQ
  obtain ⟨d,e,ne,rfl⟩ := card_eq_two.mp sz
  have ds := mem_powersetCard.mp (hd (sub (by simp : d ∈ ({d,e} : Finset _))))
  have es := mem_powersetCard.mp (hd (sub (by simp : e ∈ ({d,e} : Finset _))))
  have hlt : (d∩e).card < 4 := by
    by_contra! h
    have one := eq_of_subset_of_card_le (inter_subset_left (s₁ := d) (s₂ := e)) (ds.2 ▸ h)
    have two := eq_of_subset_of_card_le (inter_subset_right (s₁ := d) (s₂ := e)) (es.2 ▸ h)
    exact ne (one.symm.trans two)
  by_cases haveB : ∃ B ∈ X.powersetCard 3, B⊆d ∧ B⊆e
  · obtain ⟨B,hB,hBd,hBe⟩ := haveB
    have z := card_le_card (subset_inter hBd hBe)
    have sb := (mem_powersetCard.mp hB).2
    have hi : (d∩e).card=3 := by omega
    have un := card_union_add_card_inter d e
    have hu : d∪e ∈ X.powersetCard 5 :=
      mem_powersetCard.mpr ⟨union_subset ds.1 es.1,by omega⟩
    have small : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      have ident (z) (hz : z ∈ (X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) :
          z=d∩e := by
        obtain ⟨hz,holds⟩ := mem_filter.mp hz
        apply eq_of_subset_of_card_le (subset_inter (holds d (by simp)) (holds e (by simp)))
        rw [hi,(mem_powersetCard.mp hz).2]
      exact (ident a ha).trans (ident b hb).symm
    apply small.trans
    apply card_pos.mpr
    exact ⟨d∪e,mem_filter.mpr ⟨hu,by simp⟩⟩
  · have no : ((X.powersetCard 3).filter (fun a => ∀ b ∈ ({d,e}:Finset _), a⊆b)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      obtain ⟨ha,ok⟩ := mem_filter.mp ha
      exact haveB ⟨a,ha,ok d (by simp),ok e (by simp)⟩
    rw [no,card_empty]
    exact Nat.zero_le _

lemma shadow_budget (X : Finset α) (D : Finset (Finset α)) (hX : X.card=37)
    (hd : D ⊆ X.powersetCard 4) :
    ((X.powersetCard 5).filter fun Y => ∃ d ∈ D, d⊆Y).card ≤ 25*D.card + 46620 := by
  let A := X.powersetCard 3
  let Z := X.powersetCard 5
  let n (B : Finset α) := (D.filter (B ⊆ ·)).card
  let k (Y : Finset α) := (D.filter (· ⊆ Y)).card
  have na : (∑ B ∈ A, n B) = 4*D.card := by
    change (∑ B ∈ A, (D.filter (B⊆·)).card) = _
    rw [exchange A D (fun B d => B⊆d)]
    have one (d) (h : d∈D) : (A.filter (·⊆d)).card=4 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [A]
      rw [restrict_below _ _ s,card_powersetCard,sz]; decide
    simpa [mul_comm] using sum_congr rfl one
  have kz : (∑ Y ∈ Z, k Y) = 33*D.card := by
    change (∑ Y ∈ Z, (D.filter (·⊆Y)).card) = _
    rw [exchange Z D (fun Y d => d⊆Y)]
    have one (d) (h : d∈D) : (Z.filter (d⊆·)).card=33 := by
      obtain ⟨s,sz⟩ := mem_powersetCard.mp (hd h)
      dsimp only [Z]
      rw [card_filter_powersetCard_subset _ _ _ s (by omega),sz,hX]; decide
    simpa [mul_comm] using sum_congr rfl one
  have choose_low (a : ℕ) : 5*a ≤ a.choose 2 + 15 := by
    induction a with
    | zero => decide
    | succ a ih =>
      by_cases h : a<5
      · interval_cases a <;> decide
      · have iden : (a+1).choose 2 = a + a.choose 2 := by simpa only [Nat.choose_one_right] using Nat.choose_succ_succ a 1
        omega
  have countA : A.card=7770 := by dsimp only [A]; rw [card_powersetCard,hX]; decide
  have lo := sum_le_sum (s := A) (fun B _ => choose_low (n B))
  simp only [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul,countA,na] at lo
  have common := pair_shadow X D hd
  change (∑ B ∈ A, (n B).choose 2) ≤ ∑ Y ∈ Z, (k Y).choose 2 at common
  have upper (Y) (hY : Y∈Z) : 2*(k Y).choose 2 + 5*(if 0<k Y then 1 else 0) ≤ 5*k Y := by
    have h : D.filter (·⊆Y) ⊆ Y.powersetCard 4 := fun d h => mem_powersetCard.mpr
      ⟨(mem_filter.mp h).2,(mem_powersetCard.mp (hd (mem_filter.mp h).1)).2⟩
    have bound := card_le_card h
    rw [card_powersetCard,(mem_powersetCard.mp hY).2] at bound
    change k Y ≤ 5 at bound
    generalize e : k Y = a at *
    interval_cases a <;> decide
  have up := sum_le_sum upper
  simp only [sum_add_distrib,←mul_sum,kz] at up
  have c : ((X.powersetCard 5).filter fun Y => ∃ d ∈ D,d⊆Y).card =
      ∑ Y ∈ Z, if 0<k Y then 1 else 0 := by
    rw [card_filter]
    apply sum_congr rfl
    intro Y _
    have iff : (∃ d ∈ D,d⊆Y) ↔ 0<k Y := by simp only [k,card_pos,filter_nonempty_iff]
    simp only [iff]
  rw [c]
  omega

end OMA.R1H3R1H1R1.Overlap

namespace OMA.R1H3R1H1R1.Overlap
open Finset
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma vertex_fiber (X : Finset α) (c : Finset α → ℝ) (a : α) (r : ℝ)
    : (((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)).card ≤
      (((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card := by
  apply card_le_card_of_injOn (fun T : Finset α => T.erase a)
  · intro T hT
    obtain ⟨hT,col⟩ := mem_filter.mp hT
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hT
    have ha := singleton_subset_iff.mp contains
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨erase_subset_erase _ sub,?_⟩,?_⟩
    · rw [card_erase_of_mem ha,sz]
    · simpa only [insert_erase ha] using col
  · intro T hT U hU eq
    have h (V) (hv : V ∈ ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T=r)) :
        a∈V := singleton_subset_iff.mp (mem_filter.mp (mem_filter.mp hv).1).2
    exact (insert_erase (h _ hT)).symm.trans ((congrArg (insert a) eq).trans (insert_erase (h _ hU)))

lemma edge_fiber (X B : Finset α) (c : Finset α → ℝ) (r : ℝ) (sb : B.card=2)
    (cap : ((X\B).filter fun z => c (insert z B)=r).card ≤ 2) :
    (((X.powersetCard 3).filter (B ⊆ ·)).filter (fun T => c T=r)).card ≤ 2 := by
  let S := ((X.powersetCard 3).filter (B ⊆ ·)).filter fun T => c T=r
  let Z := (X\B).filter fun z => c (insert z B)=r
  have sub : S ⊆ Z.image (fun z => insert z B) := by
    intro T h
    obtain ⟨hT,col⟩ := mem_filter.mp h
    obtain ⟨hT,contains⟩ := mem_filter.mp hT
    obtain ⟨tx,st⟩ := mem_powersetCard.mp hT
    have cs : (T\B).card=1 := by rw [card_sdiff_of_subset contains,st,sb]
    obtain ⟨z,hz⟩ := card_eq_one.mp cs
    have inD : z∈T\B := by rw [hz]; simp
    have eq : insert z B=T := by
      rw [←singleton_union,←hz,sdiff_union_of_subset contains]
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_sdiff.mpr
      ⟨tx (mem_sdiff.mp inD).1,(mem_sdiff.mp inD).2⟩,eq ▸ col⟩,eq⟩
  exact (card_le_card sub).trans (card_image_le.trans cap)

end OMA.R1H3R1H1R1.Overlap


namespace OMA.R1H3R1H1R1.Geo
open Finset EuclideanGeometry Erdos827
open scoped Classical

lemma dist_sq_two (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

lemma det_ne_zero {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p₁ p₂ p₃ : ℝ²} (h₁ : p₁ ∈ X) (h₂ : p₂ ∈ X) (h₃ : p₃ ∈ X)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) ≠ 0 := by
  intro hdet
  have hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set ℝ²) := gp.1 h₁ h₂ h₃ h12 h23 h13
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₁, p₂ - p₁, ?_⟩
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz1 | hz2 | hz3
    · refine ⟨0, ?_⟩
      ext i
      simp [hz1]
    · refine ⟨1, ?_⟩
      ext i
      simp [hz2, vadd_eq_add]
    · rw [hz3]
      by_cases hx : p₂ 0 - p₁ 0 = 0
      · have hy : p₂ 1 - p₁ 1 ≠ 0 := by
          intro hy
          apply h12
          have h00 : p₁ 0 = p₂ 0 := by linarith
          have h11 : p₁ 1 = p₂ 1 := by linarith
          ext i; fin_cases i; exact h00; exact h11
        have hx3 : p₃ 0 - p₁ 0 = 0 := by
          rw [hx, zero_mul, zero_sub, neg_eq_zero] at hdet
          exact (mul_eq_zero.mp hdet).resolve_left hy
        let t1 := (p₃ 1 - p₁ 1) / (p₂ 1 - p₁ 1)
        refine ⟨t1, ?_⟩
        have hp0 : (t1 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
          simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          rw [hx, mul_zero, zero_add]; linarith
        have hp1 : (t1 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
          simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hy]
          ring
        ext i; fin_cases i
        · exact hp0.symm
        · exact hp1.symm
      · let t0 := (p₃ 0 - p₁ 0) / (p₂ 0 - p₁ 0)
        refine ⟨t0, ?_⟩
        have hp0 : (t0 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
          simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hx]
          ring
        have hp1 : (t0 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
          simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [hx]
          linarith
        ext i; fin_cases i
        · exact hp0.symm
        · exact hp1.symm

lemma distinct4 {α : Type*} [DecidableEq α] {b₁ b₂ b₃ b₄ : α}
    (h : ({b₁, b₂, b₃, b₄} : Finset α).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : α) : ({x, y, z} : Finset α).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset α) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

lemma reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1
  abel

lemma chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hpq hab hap hbp
      ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso
      apply hab
      ext i
      have H := congrArg (fun z : ℝ² => z i) h
      have K := congrArg (fun z : ℝ² => z i) k
      change p i + q i - a i = a i at H
      change p i + q i - b i = b i at K
      linarith
  · rw [sub_eq_iff_eq_add] at h
    rw [h, add_comm]

lemma reflect_circle (p q : ℝ²) {S S' : Finset ℝ²} (hS : ∀ y ∈ S', p + q - y ∈ S) (s : ℝ) :
    OnCircleOfRadius S s → OnCircleOfRadius S' s := by
  rintro ⟨o, ho⟩
  refine ⟨p + q - o, fun y hy => ?_⟩
  have := ho _ (hS y hy)
  rw [← this, dist_eq_norm, dist_eq_norm, ← norm_neg]
  congr 1
  abel

lemma centres_ne {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²)) {a x y z o o' : ℝ²}
    {r : ℝ} (ha : a ∈ X) (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hc : ({a, x, y, z} : Finset ℝ²).card = 4)
    (h1 : ∀ p ∈ ({a, x, y} : Finset ℝ²), dist p o = r)
    (h2 : ∀ p ∈ ({a, y, z} : Finset ℝ²), dist p o' = r) : o ≠ o' := by
  intro e
  subst e
  apply hNF (↑({a, x, y, z} : Finset ℝ²) : Set ℝ²)
  · intro w hw
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> assumption
  · rw [Set.ncard_coe_finset, hc]
  · refine ⟨o, r, fun w hw => ?_⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h1 _ (by simp)
    · exact h2 _ (by simp)

lemma fan_parallelogram {X : Finset ℝ²} (hNF : NoFourConcyclic (X : Set ℝ²))
    {a b₁ b₂ b₃ b₄ : ℝ²} {r : ℝ} (ha : a ∈ X) (h₁ : b₁ ∈ X) (h₂ : b₂ ∈ X) (h₃ : b₃ ∈ X)
    (h₄ : b₄ ∈ X) (a1 : a ≠ b₁) (a2 : a ≠ b₂) (a3 : a ≠ b₃) (a4 : a ≠ b₄)
    (d : b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄)
    (c12 : OnCircleOfRadius {a, b₁, b₂} r) (c23 : OnCircleOfRadius {a, b₂, b₃} r)
    (c34 : OnCircleOfRadius {a, b₃, b₄} r) (c41 : OnCircleOfRadius {a, b₄, b₁} r) :
    b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  obtain ⟨o₁, k₁⟩ := c12
  obtain ⟨o₃, k₃⟩ := c23
  obtain ⟨o₄, k₄⟩ := c34
  obtain ⟨o₂, k₂⟩ := c41
  have card4 (w x y z : ℝ²) (wx : w ≠ x) (wy : w ≠ y) (wz : w ≠ z) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) : ({w, x, y, z} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [wx, wy, wz]), card_insert_of_notMem (by simp [xy, xz]),
      card_pair yz]
  have n12 : o₁ ≠ o₂ := by
    refine centres_ne (r := r) hNF ha h₂ h₁ h₄ (card4 _ _ _ _ a2 a1 a4 d12.symm d24 d14) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n13 : o₁ ≠ o₃ := by
    refine centres_ne (r := r) hNF ha h₁ h₂ h₃ (card4 _ _ _ _ a1 a2 a3 d12 d13 d23) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₁; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n24 : o₂ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₁ h₄ h₃ (card4 _ _ _ _ a1 a4 a3 d14 d13 d34.symm) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₂; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have n34 : o₃ ≠ o₄ := by
    refine centres_ne (r := r) hNF ha h₂ h₃ h₄ (card4 _ _ _ _ a2 a3 a4 d23 d24 d34) (fun p hp => ?_)
      (fun p hp => ?_)
    · apply k₃; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
    · apply k₄; simp only [mem_insert, mem_singleton] at hp ⊢; tauto
  have hb := chord_sum a1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ b₁ (by simp))
    (k₂ b₁ (by simp))
  have hc := chord_sum a2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ b₂ (by simp))
    (k₃ b₂ (by simp))
  have hd := chord_sum a4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ b₄ (by simp))
    (k₄ b₄ (by simp))
  have he := chord_sum a3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ b₃ (by simp))
    (k₄ b₃ (by simp))
  have : (a + b₁) + (a + b₃) = (a + b₂) + (a + b₄) := by
    rw [hb, hc, hd, he]; abel
  have k := congrArg (fun z => z - (a + a)) this
  have l : (a + b₁) + (a + b₃) - (a + a) = b₁ + b₃ := by abel
  have m : (a + b₂) + (a + b₄) - (a + a) = b₂ + b₄ := by abel
  change (a + b₁) + (a + b₃) - (a + a) = (a + b₂) + (a + b₄) - (a + a) at k
  rw [l, m] at k
  exact k

end OMA.R1H3R1H1R1.Geo

namespace OMA.R1H3R1H1R1.Count
open Finset OMA.R1H3R1H1R1.Overlap OMA.R1H3R1H1R1.Geo
open scoped Classical
variable {α : Type*} [DecidableEq α]

private lemma card_filter_prod {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (S : Finset β) (T : Finset γ) (P : β → γ → Prop) [∀ b c, Decidable (P b c)] :
    ((S ×ˢ T).filter (fun x => P x.1 x.2)).card = ∑ b ∈ S, (T.filter (P b)).card := by
  simp only [card_filter, sum_product]

lemma Gv_card (X : Finset α) (hX : X.card = 37) {a : α} (ha : a ∈ X) :
    ((X.powersetCard 3).filter (a ∈ ·)).card = 630 := by
  have eq : ((X.powersetCard 3).filter (a ∈ ·)) =
      ((X.erase a).powersetCard 2).image (insert a) := by
    ext T
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨TX, T3⟩, haT⟩
      refine ⟨T.erase a, ⟨?_, ?_⟩, insert_erase haT⟩
      · intro x hx
        exact mem_erase.mpr ⟨(mem_erase.mp hx).1, TX (erase_subset _ _ hx)⟩
      · rw [card_erase_of_mem haT, T3]
    · rintro ⟨B, ⟨BX, B2⟩, rfl⟩
      have anB : a ∉ B := fun h => notMem_erase a X (BX h)
      exact ⟨⟨insert_subset ha (BX.trans (erase_subset _ _)),
        by rw [card_insert_of_notMem anB, B2]⟩, mem_insert_self _ _⟩
  rw [eq, card_image_of_injOn]
  · rw [card_powersetCard, card_erase_of_mem ha, hX]
    decide
  · intro B hB B' hB' h
    have anB : a ∉ B := fun k => notMem_erase a X ((mem_powersetCard.mp hB).1 k)
    have anB' : a ∉ B' := fun k => notMem_erase a X ((mem_powersetCard.mp hB').1 k)
    have e := congrArg (fun S => S.erase a) h
    rwa [erase_insert anB, erase_insert anB'] at e

lemma fan_degree' (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (r : ℝ) (b : α) :
    ((((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r).filter (b ∈ ·)).card ≤ 2 := by
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases inU : b ∈ L.biUnion id
  · obtain ⟨B0, hB0, hbB0⟩ := mem_biUnion.mp inU
    have hb : b ∈ X.erase a := (mem_powersetCard.mp (mem_filter.mp hB0).1).1 hbB0
    have ba : b ≠ a := (mem_erase.mp hb).1
    let P : Finset α := {a, b}
    have sz : P.card = 2 := card_pair ba.symm
    have hP : P ⊆ X := insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hb).2)
    let T := (X \ P).filter fun z => c (insert z P) = r
    have sub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b, z} : Finset α)) := by
      intro B h
      obtain ⟨hB, bB⟩ := mem_filter.mp h
      obtain ⟨hB, col⟩ := mem_filter.mp hB
      obtain ⟨inV, szB⟩ := mem_powersetCard.mp hB
      obtain ⟨z, ne, w, eq⟩ := card_eq_two.mp szB
      rcases (show b = z ∨ b = ne by simpa [eq] using bB) with e | e
      · subst z
        have hn := mem_erase.mp (inV (show ne ∈ B by simp [eq]))
        exact mem_image.mpr ⟨ne, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2, by simp [P, hn.1, w.symm]⟩,
          by convert col using 2; ext x; simp [P, eq]; tauto⟩, eq.symm⟩
      · subst ne
        have hn := mem_erase.mp (inV (show z ∈ B by simp [eq]))
        exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn.2, by simp [P, hn.1, w]⟩,
          by convert col using 2; ext x; simp [P, eq]; tauto⟩, by rw [eq, pair_comm]⟩
    exact (card_le_card sub).trans (card_image_le.trans (edges P hP sz r))
  · have empty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro B h
      obtain ⟨hB, hb⟩ := mem_filter.mp h
      exact inU (mem_biUnion.mpr ⟨B, hB, hb⟩)
    simp [empty]

lemma fan_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (r : ℝ) :
    (((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r).card ≤ 36 := by
  let L := ((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r
  change L.card ≤ 36
  have deg (b : α) : (L.filter (b ∈ ·)).card ≤ 2 := fan_degree' X c edges ha r b
  have ex := exchange (X.erase a) L (fun b B => b ∈ B)
  have each (B) (hB : B ∈ L) : ((X.erase a).filter (· ∈ B)).card = 2 := by
    obtain ⟨sub, sz⟩ := mem_powersetCard.mp (mem_filter.mp hB).1
    rw [← sz]; congr 1; ext x; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨sub h, h⟩⟩
  rw [sum_congr rfl each, sum_const, smul_eq_mul] at ex
  have up : ∑ b ∈ X.erase a, (L.filter (b ∈ ·)).card ≤ ∑ _b ∈ X.erase a, 2 :=
    sum_le_sum fun b _ => deg b
  rw [sum_const, smul_eq_mul, card_erase_of_mem ha, hX] at up
  omega

lemma ex_vertex_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (R : Finset ℝ)
    (thin : ∀ r, r ∉ R → (((X.erase a).powersetCard 2).filter fun B => c (insert a B) = r).card ≤ 12) :
    ∑ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤ 864 * R.card := by
  have conv : ∀ r, (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r) =
      ((X.powersetCard 3).filter ({a} ⊆ ·)).filter (fun T => c T = r) := by
    intro r
    congr 1
    exact filter_congr (fun T _ => singleton_subset_iff.symm)
  have m36 : ∀ r, ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)).card ≤ 36 := by
    intro r
    rw [conv]
    exact (vertex_fiber X c a r).trans (fan_le X c hX edges ha r)
  have term : ∀ g ∈ ((X.powersetCard 3).filter (a ∈ ·)),
      (((((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = c g)).card - 12) ≤
      if c g ∈ R then 24 else 0 := by
    intro g _
    split_ifs with h
    · have := m36 (c g); omega
    · have := (vertex_fiber X c a (c g)).trans (thin (c g) h)
      rw [← conv] at this
      omega
  refine (sum_le_sum term).trans ?_
  rw [← sum_filter, sum_const, smul_eq_mul]
  have sub : (((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R) ⊆
      R.biUnion (fun r => (((X.powersetCard 3).filter (a ∈ ·))).filter (fun q => c q = r)) := by
    intro g hg
    obtain ⟨hg, hR⟩ := mem_filter.mp hg
    exact mem_biUnion.mpr ⟨c g, hR, mem_filter.mpr ⟨hg, rfl⟩⟩
  have le : ((((X.powersetCard 3).filter (a ∈ ·))).filter (fun g => c g ∈ R)).card ≤ 36 * R.card := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    calc _ ≤ ∑ r ∈ R, 36 := sum_le_sum (fun r _ => m36 r)
      _ = 36 * R.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega

lemma adj_at_deg_le_two (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {g : Finset α} (hg : g ∈ (X.powersetCard 3).filter (a ∈ ·)) :
    (((X.powersetCard 3).filter (a ∈ ·)).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤ 2 := by
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  obtain ⟨hg3, hag⟩ := mem_filter.mp hg
  obtain ⟨gX, g3⟩ := mem_powersetCard.mp hg3
  have ge2 : (g.erase a).card = 2 := by rw [card_erase_of_mem hag, g3]
  obtain ⟨u, v, uv, huv⟩ := card_eq_two.mp ge2
  have uX : u ∈ X := gX (erase_subset _ _ (by rw [huv]; simp))
  have vX : v ∈ X := gX (erase_subset _ _ (by rw [huv]; simp))
  have au : a ≠ u := (mem_erase.mp (by rw [huv]; simp : u ∈ g.erase a)).1.symm
  have av : a ≠ v := (mem_erase.mp (by rw [huv]; simp : v ∈ g.erase a)).1.symm
  have side (x : α) (hx : x ∈ X) (ax : a ≠ x) (hxg : x ∈ g) :
      (Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ x ∈ w)).card ≤ 1 := by
    have B2 : ({a, x} : Finset α).card = 2 := card_pair ax
    have BX' : ({a, x} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr hx)
    have fib := edge_fiber X {a, x} c (c g) B2 (edges _ BX' B2 (c g))
    have gmem : g ∈ (((X.powersetCard 3).filter ({a, x} ⊆ ·)).filter (fun T => c T = c g)) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hg3, ?_⟩, rfl⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hag
      · rwa [mem_singleton.mp hz]
    have sub : Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ x ∈ w) ⊆
        (((X.powersetCard 3).filter ({a, x} ⊆ ·)).filter (fun T => c T = c g)).erase g := by
      intro w hw
      obtain ⟨hwG, ne, col, xw⟩ := mem_filter.mp hw
      obtain ⟨hw3, haw⟩ := mem_filter.mp hwG
      refine mem_erase.mpr ⟨ne, mem_filter.mpr ⟨mem_filter.mpr ⟨hw3, ?_⟩, col⟩⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact haw
      · rwa [mem_singleton.mp hz]
    have le1 := card_le_card sub
    rw [card_erase_of_mem gmem] at le1
    omega
  have split : Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2) ⊆
      Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ u ∈ w) ∪
      Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ v ∈ w) := by
    intro w hw
    obtain ⟨hwG, ne, col, i2⟩ := mem_filter.mp hw
    obtain ⟨hw3, haw⟩ := mem_filter.mp hwG
    have ai : a ∈ g ∩ w := mem_inter.mpr ⟨hag, haw⟩
    have pos : 0 < ((g ∩ w).erase a).card := by rw [card_erase_of_mem ai, i2]; decide
    obtain ⟨z, hz⟩ := card_pos.mp pos
    obtain ⟨az, hzw⟩ := mem_erase.mp hz
    have zg : z ∈ g.erase a := mem_erase.mpr ⟨az, (mem_inter.mp hzw).1⟩
    rw [huv] at zg
    rcases mem_insert.mp zg with rfl | zg
    · exact mem_union_left _ (mem_filter.mpr ⟨hwG, ne, col, (mem_inter.mp hzw).2⟩)
    · rw [mem_singleton.mp zg] at hzw
      exact mem_union_right _ (mem_filter.mpr ⟨hwG, ne, col, (mem_inter.mp hzw).2⟩)
  have c1 := side u uX au (erase_subset _ _ (by rw [huv]; simp))
  have c2 := side v vX av (erase_subset _ _ (by rw [huv]; simp))
  exact (card_le_card split).trans ((card_union_le _ _).trans (by omega))

lemma class_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) (r : ℝ) :
    ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card ≤ 4 := by
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have dbl := exchange Q ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)) (fun u e => u ∈ e)
  have rhs : ∀ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r),
      (Q.filter (fun u => u ∈ e)).card = 2 := by
    intro e he
    obtain ⟨eQ, e2⟩ := mem_powersetCard.mp (mem_filter.mp he).1
    have : Q.filter (fun u => u ∈ e) = e := by
      ext z; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨eQ h, h⟩⟩
    rw [this, e2]
  have lhs : ∀ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 2 := by
    intro u hu
    have uX : u ∈ X := erase_subset a X (QX hu)
    have au : a ≠ u := fun h => by rw [← h] at hu; exact notMem_erase a X (QX hu)
    have B2 : ({a, u} : Finset α).card = 2 := card_pair au
    have BX : ({a, u} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr uX)
    have fib := edge_fiber X {a, u} c r B2 (edges _ BX B2 r)
    refine le_trans (card_le_card_of_injOn (fun e => insert a e) ?_ ?_) fib
    · intro e he
      obtain ⟨he, ue⟩ := mem_filter.mp he
      obtain ⟨he, col⟩ := mem_filter.mp he
      obtain ⟨eQ, e2⟩ := mem_powersetCard.mp he
      have ae : a ∉ e := fun h => notMem_erase a X (QX (eQ h))
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, col⟩
      · exact insert_subset ha (eQ.trans (QX.trans (erase_subset a X)))
      · rw [card_insert_of_notMem ae, e2]
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_insert_self _ _
        · rw [mem_singleton.mp hx]; exact mem_insert_of_mem ue
    · intro e he e' he' h
      have ae : a ∉ e := fun k => notMem_erase a X (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he).1).1).1 k))
      have ae' : a ∉ e' := fun k => notMem_erase a X (QX ((mem_powersetCard.mp (mem_filter.mp (mem_filter.mp he').1).1).1 k))
      have := congrArg (fun S => S.erase a) h
      rwa [erase_insert ae, erase_insert ae'] at this
  have top : ∑ u ∈ Q, (((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).filter
      (fun e => u ∈ e)).card ≤ 8 := by
    calc _ ≤ ∑ _u ∈ Q, 2 := sum_le_sum lhs
      _ = 8 := by rw [sum_const, Q4, smul_eq_mul]
  have bot : 2 * ((Q.powersetCard 2).filter (fun e => c (insert a e) = r)).card =
      ∑ e ∈ (Q.powersetCard 2).filter (fun e => c (insert a e) = r), (Q.filter (fun u => u ∈ e)).card := by
    rw [sum_congr rfl rhs, sum_const, smul_eq_mul, mul_comm]
  omega

private lemma cyc_pair_cyc (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    let Ga := (X.powersetCard 3).filter (a ∈ ·)
    let mid (x : Finset α × Finset α) :=
      Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
    let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
      x.1 ∪ x.2 = insert a Q ∧ 2 ≤ (mid x).card)
    ∀ x ∈ M2, ∃ b₁ b₂ b₃ b₄ : α, Q = {b₁, b₂, b₃, b₄} ∧
      x.1 = {a, b₁, b₂} ∧ x.2 = {a, b₃, b₄} ∧
      {a, b₂, b₃} ∈ mid x ∧ {a, b₄, b₁} ∈ mid x := by
  dsimp only
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  let mid (x : Finset α × Finset α) :=
    Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
  let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
    x.1 ∪ x.2 = insert a Q ∧ 2 ≤ (mid x).card)
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have anQ : a ∉ Q := fun h => notMem_erase a X (QX h)
  · intro x hx
    obtain ⟨hxP, ne, col, i1, un, m2⟩ := mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨x1_3, ax1⟩ := mem_filter.mp hx1
    obtain ⟨x2_3, ax2⟩ := mem_filter.mp hx2
    have c1 : (x.1.erase a).card = 2 := by rw [card_erase_of_mem ax1, (mem_powersetCard.mp x1_3).2]
    have c2 : (x.2.erase a).card = 2 := by rw [card_erase_of_mem ax2, (mem_powersetCard.mp x2_3).2]
    obtain ⟨b₁, b₂, d12, hb12⟩ := card_eq_two.mp c1
    obtain ⟨b₃, b₄, d34, hb34⟩ := card_eq_two.mp c2
    have e1 : x.1 = {a, b₁, b₂} := by
      have : x.1 = insert a (x.1.erase a) := (insert_erase ax1).symm
      rw [this, hb12]
    have e2 : x.2 = {a, b₃, b₄} := by
      have : x.2 = insert a (x.2.erase a) := (insert_erase ax2).symm
      rw [this, hb34]
    have Qeq : Q = {b₁, b₂, b₃, b₄} := by
      have hQ1 : Q = (insert a Q).erase a := (erase_insert anQ).symm
      rw [hQ1, ← un]
      ext z
      simp only [mem_erase, mem_union, e1, e2, mem_insert, mem_singleton]
      constructor
      · rintro ⟨za, hz⟩
        rcases hz with (rfl | rfl | rfl) | (rfl | rfl | rfl)
        · exact (za rfl).elim
        · simp
        · simp
        · exact (za rfl).elim
        · simp
        · simp
      · rintro (rfl | rfl | rfl | rfl)
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb12]; simp : z ∈ x.1.erase a)).1 e
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb12]; simp : z ∈ x.1.erase a)).1 e
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb34]; simp : z ∈ x.2.erase a)).1 e
        · refine ⟨?_, by simp⟩
          intro e; exact (mem_erase.mp (by rw [hb34]; simp : z ∈ x.2.erase a)).1 e
    obtain ⟨dd12, dd13, dd14, dd23, dd24, dd34⟩ := distinct4 (Qeq ▸ Q4)
    have ab1 : a ≠ b₁ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have ab2 : a ≠ b₂ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have ab3 : a ≠ b₃ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have ab4 : a ≠ b₄ := fun e => anQ (Qeq ▸ e ▸ by simp)
    have mid_shape : ∀ h ∈ mid x, h = {a, b₁, b₃} ∨ h = {a, b₁, b₄} ∨ h = {a, b₂, b₃} ∨ h = {a, b₂, b₄} := by
      intro h hh
      obtain ⟨hhG, hne1, hcol, hi1, hne2, hi2⟩ := mem_filter.mp hh
      obtain ⟨hh3, ah⟩ := mem_filter.mp hhG
      have h1pos : 0 < ((x.1 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ah⟩), hi1]; decide
      have h2pos : 0 < ((x.2 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax2, ah⟩), hi2]; decide
      obtain ⟨u, hu⟩ := card_pos.mp h1pos
      obtain ⟨v, hv⟩ := card_pos.mp h2pos
      obtain ⟨au, hu⟩ := mem_erase.mp hu
      obtain ⟨av, hv⟩ := mem_erase.mp hv
      have hu1 : u ∈ x.1.erase a := mem_erase.mpr ⟨au, (mem_inter.mp hu).1⟩
      have hv2 : v ∈ x.2.erase a := mem_erase.mpr ⟨av, (mem_inter.mp hv).1⟩
      have uv : u ≠ v := by
        intro e; subst e
        have u12 : u ∈ (x.1 ∩ x.2).erase a := mem_erase.mpr ⟨au, mem_inter.mpr ⟨(mem_inter.mp hu).1, (mem_inter.mp hv).1⟩⟩
        have e0 : (x.1 ∩ x.2).erase a = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), i1])
        rw [e0] at u12; exact absurd u12 (notMem_empty _)
      have hsub : ({a, u, v} : Finset α) ⊆ h := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ah
        · exact (mem_inter.mp hu).2
        · exact (mem_inter.mp hv).2
      have hcard : ({a, u, v} : Finset α).card = 3 := card_eq_three.mpr ⟨a, u, v, au.symm, av.symm, uv, rfl⟩
      have heq : h = {a, u, v} := (eq_of_subset_of_card_le hsub (by rw [hcard, (mem_powersetCard.mp hh3).2])).symm
      rw [hb12] at hu1; rw [hb34] at hv2
      rcases mem_insert.mp hu1 with rfl | hu1 <;> rcases mem_insert.mp hv2 with rfl | hv2
      · left; exact heq
      · rw [mem_singleton.mp hv2] at heq; right; left; exact heq
      · rw [mem_singleton.mp hu1] at heq; right; right; left; exact heq
      · rw [mem_singleton.mp hu1, mem_singleton.mp hv2] at heq; right; right; right; exact heq
    have no_common : ∀ u ∈ ({b₁, b₂, b₃, b₄} : Finset α), ∀ v₁ v₂ : α,
        u ≠ v₁ → u ≠ v₂ → v₁ ≠ v₂ → {a, u, v₁} ∈ X.powersetCard 3 → {a, u, v₂} ∈ X.powersetCard 3 →
        ∀ v₃ : α, u ≠ v₃ → v₁ ≠ v₃ → v₂ ≠ v₃ → {a, u, v₃} ∈ X.powersetCard 3 →
        c {a, u, v₁} = c x.1 → c {a, u, v₂} = c x.1 → c {a, u, v₃} = c x.1 → False := by
      intro u hu v₁ v₂ uv1 uv2 v12 hv1 hv2 v₃ uv3 v13 v23 hv3 c1eq c2eq c3eq
      have uX : u ∈ X := erase_subset _ _ (QX (Qeq ▸ hu))
      have au : a ≠ u := fun e => anQ (Qeq ▸ e ▸ hu)
      have B2 : ({a, u} : Finset α).card = 2 := card_pair au
      have BX : ({a, u} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr uX)
      have ed := edges {a, u} BX B2 (c x.1)
      have mem_of (v : α) (uv : u ≠ v) (hv : {a, u, v} ∈ X.powersetCard 3) (cv : c {a, u, v} = c x.1) :
          v ∈ (X \ {a, u}).filter (fun z => c (insert z {a, u}) = c x.1) := by
        have hsub := (mem_powersetCard.mp hv).1
        have h3 := (mem_powersetCard.mp hv).2
        have av : a ≠ v := by
          intro e
          have heq3 : ({a, u, v} : Finset α) = {u, a} := by rw [← e]; ext z; simp only [mem_insert, mem_singleton]; tauto
          have cle := heq3 ▸ (card_le_two : ({u, a} : Finset α).card ≤ 2)
          omega
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hsub (by simp), by simp [av.symm, uv.symm]⟩, ?_⟩
        have eq_vau : insert v ({a, u} : Finset α) = {a, u, v} := by
          ext z; simp only [mem_insert, mem_singleton]; tauto
        rw [eq_vau]
        exact cv
      have sub3 : ({v₁, v₂, v₃} : Finset α) ⊆ (X \ {a, u}).filter (fun z => c (insert z {a, u}) = c x.1) := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_of _ uv1 hv1 c1eq
        · exact mem_of _ uv2 hv2 c2eq
        · exact mem_of _ uv3 hv3 c3eq
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨v₁, v₂, v₃, v12, v13, v23, rfl⟩] at c3
      omega
    obtain ⟨hA, hhA, hB, hhB, hAB⟩ := one_lt_card.mp m2
    have mem3 (p q : α) (hp : p ∈ Q) (hq : q ∈ Q) (hpq : p ≠ q) : {a, p, q} ∈ X.powersetCard 3 := by
      refine mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact ha
        · exact erase_subset _ _ (QX hp)
        · exact erase_subset _ _ (QX hq)
      · exact card_eq_three.mpr ⟨a, p, q, fun e => anQ (e ▸ hp), fun e => anQ (e ▸ hq), hpq, rfl⟩
    have sw (p q : α) : ({a, p, q} : Finset α) = {a, q, p} := by rw [pair_comm p q]
    have hb1Q : b₁ ∈ Q := by rw [Qeq]; simp
    have hb2Q : b₂ ∈ Q := by rw [Qeq]; simp
    have hb3Q : b₃ ∈ Q := by rw [Qeq]; simp
    have hb4Q : b₄ ∈ Q := by rw [Qeq]; simp
    have hx1_eq : ({a, b₁, b₂} : Finset α) ∈ X.powersetCard 3 := e1 ▸ x1_3
    have hx2_eq : ({a, b₃, b₄} : Finset α) ∈ X.powersetCard 3 := e2 ▸ x2_3
    have cx1 : c {a, b₁, b₂} = c x.1 := by rw [← e1]
    have cx2 : c {a, b₃, b₄} = c x.1 := by rw [← e2]; exact col
    have not_both : ∀ h ∈ mid x, h = {a, b₁, b₃} → ∀ h' ∈ mid x, h' ≠ {a, b₁, b₄} ∧ h' ≠ {a, b₂, b₃} := by
      intro h hh eh h' hh'
      have ch := (mem_filter.mp hh).2.2.1
      have ch' := (mem_filter.mp hh').2.2.1
      rw [eh] at ch
      refine ⟨?_, ?_⟩
      · intro eh'
        rw [eh'] at ch'
        exact no_common b₁ (by simp) b₂ b₃ dd12 dd13 dd23 hx1_eq
          (mem3 b₁ b₃ hb1Q hb3Q dd13)
          b₄ dd14 dd24 dd34 (mem3 b₁ b₄ hb1Q hb4Q dd14)
          cx1 ch ch'
      · intro eh'
        rw [eh'] at ch'
        exact no_common b₃ (by simp) b₄ b₁ dd34 dd13.symm dd14.symm hx2_eq
          (mem3 b₃ b₁ hb3Q hb1Q dd13.symm)
          b₂ dd23.symm dd24.symm dd12
          (mem3 b₃ b₂ hb3Q hb2Q dd23.symm)
          cx2 (by rw [sw b₃ b₁]; exact ch) (by rw [sw b₃ b₂]; exact ch')
    have not_both2 : ∀ h ∈ mid x, h = {a, b₁, b₄} → ∀ h' ∈ mid x, h' ≠ {a, b₂, b₄} := by
      intro h hh eh h' hh' eh'
      have ch := (mem_filter.mp hh).2.2.1
      have ch' := (mem_filter.mp hh').2.2.1
      rw [eh] at ch; rw [eh'] at ch'
      exact no_common b₄ (by simp) b₃ b₁ dd34.symm dd14.symm dd13.symm
        (sw b₄ b₃ ▸ hx2_eq)
        (mem3 b₄ b₁ hb4Q hb1Q dd14.symm)
        b₂ dd24.symm dd23.symm dd12
        (mem3 b₄ b₂ hb4Q hb2Q dd24.symm)
        (by rw [sw b₄ b₃]; exact cx2)
        (by rw [sw b₄ b₁]; exact ch)
        (by rw [sw b₄ b₂]; exact ch')
    have not_both3 : ∀ h ∈ mid x, h = {a, b₂, b₃} → ∀ h' ∈ mid x, h' ≠ {a, b₂, b₄} := by
      intro h hh eh h' hh' eh'
      have ch := (mem_filter.mp hh).2.2.1
      have ch' := (mem_filter.mp hh').2.2.1
      rw [eh] at ch; rw [eh'] at ch'
      exact no_common b₂ (by simp) b₁ b₃ dd12.symm dd23 dd13
        (sw b₂ b₁ ▸ hx1_eq)
        (mem3 b₂ b₃ hb2Q hb3Q dd23)
        b₄ dd24 dd14 dd34 (mem3 b₂ b₄ hb2Q hb4Q dd24)
        (by rw [sw b₂ b₁]; exact cx1) ch ch'
    have not13_14 : ¬ ({a, b₁, b₃} ∈ mid x ∧ {a, b₁, b₄} ∈ mid x) :=
      fun ⟨h1, h2⟩ => (not_both _ h1 rfl _ h2).1 rfl
    have not13_23 : ¬ ({a, b₁, b₃} ∈ mid x ∧ {a, b₂, b₃} ∈ mid x) :=
      fun ⟨h1, h2⟩ => (not_both _ h1 rfl _ h2).2 rfl
    have not14_24 : ¬ ({a, b₁, b₄} ∈ mid x ∧ {a, b₂, b₄} ∈ mid x) :=
      fun ⟨h1, h2⟩ => not_both2 _ h1 rfl _ h2 rfl
    have not23_24 : ¬ ({a, b₂, b₃} ∈ mid x ∧ {a, b₂, b₄} ∈ mid x) :=
      fun ⟨h1, h2⟩ => not_both3 _ h1 rfl _ h2 rfl
    have two_of (p q : Finset α) (hp : p ∈ mid x) (hq : q ∈ mid x) (hpq : p ≠ q) :
        ({a, b₁, b₃} ∈ mid x ∧ {a, b₂, b₄} ∈ mid x) ∨
        ({a, b₁, b₄} ∈ mid x ∧ {a, b₂, b₃} ∈ mid x) := by
      rcases mid_shape p hp with rfl | rfl | rfl | rfl
      · rcases mid_shape q hq with h | h | h | h
        · exact absurd h.symm hpq
        · exact absurd ⟨hp, h ▸ hq⟩ not13_14
        · exact absurd ⟨hp, h ▸ hq⟩ not13_23
        · exact Or.inl ⟨hp, h ▸ hq⟩
      · rcases mid_shape q hq with h | h | h | h
        · exact absurd ⟨h ▸ hq, hp⟩ not13_14
        · exact absurd h.symm hpq
        · exact Or.inr ⟨hp, h ▸ hq⟩
        · exact absurd ⟨hp, h ▸ hq⟩ not14_24
      · rcases mid_shape q hq with h | h | h | h
        · exact absurd ⟨h ▸ hq, hp⟩ not13_23
        · exact Or.inr ⟨h ▸ hq, hp⟩
        · exact absurd h.symm hpq
        · exact absurd ⟨hp, h ▸ hq⟩ not23_24
      · rcases mid_shape q hq with h | h | h | h
        · exact Or.inl ⟨h ▸ hq, hp⟩
        · exact absurd ⟨h ▸ hq, hp⟩ not14_24
        · exact absurd ⟨h ▸ hq, hp⟩ not23_24
        · exact absurd h.symm hpq
    rcases two_of hA hB hhA hhB hAB with ⟨h13, h24⟩ | ⟨h14, h23⟩
    · refine ⟨b₁, b₂, b₄, b₃, ?_, e1, ?_, h24, ?_⟩
      · rw [Qeq, pair_comm b₃ b₄]
      · rw [e2, pair_comm b₃ b₄]
      · exact (sw b₃ b₁).symm ▸ h13
    · refine ⟨b₁, b₂, b₃, b₄, Qeq, e1, e2, h23, ?_⟩
      exact (sw b₄ b₁).symm ▸ h14

lemma cyc_middles_le_four (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) {Q : Finset α} (hQ : Q ∈ (X.erase a).powersetCard 4) :
    let Ga := (X.powersetCard 3).filter (a ∈ ·)
    let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
      x.1 ∪ x.2 = insert a Q ∧
      2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧
        h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)
    M2.card ≤ 4 ∧ (M2.Nonempty → ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r) := by
  dsimp only
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  let mid (x : Finset α × Finset α) :=
    Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
  let M2 := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1 ∧
    x.1 ∪ x.2 = insert a Q ∧ 2 ≤ (mid x).card)
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have anQ : a ∉ Q := fun h => notMem_erase a X (QX h)
  have pair_cyc := cyc_pair_cyc X c edges ha hQ
  constructor
  · by_cases hne : M2.Nonempty
    · obtain ⟨x0, hx0⟩ := hne
      obtain ⟨b₁, b₂, b₃, b₄, hQeq, hx0_1, hx0_2, hm1, hm2⟩ := pair_cyc x0 hx0
      let r0 := c x0.1
      have h4_eq : ∀ b₁' b₂' b₃' b₄' : α, Q = {b₁', b₂', b₃', b₄'} →
          ({{b₁', b₂'}, {b₂', b₃'}, {b₃', b₄'}, {b₄', b₁'}} : Finset (Finset α)).card = 4 := by
        intro u1 u2 u3 u4 hQu
        obtain ⟨u12, u13, u14, u23, u24, u34⟩ := distinct4 (hQu ▸ Q4)
        have nmem (s t p q : α) (hne1 : s ≠ p ∧ s ≠ q) :
            ({s, t} : Finset α) ≠ {p, q} := by
          intro k
          have hs : s ∈ ({p, q} : Finset α) := by rw [← k]; simp
          rcases mem_insert.mp hs with h | h
          · exact hne1.1 h
          · exact hne1.2 (mem_singleton.mp h)
        rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
        · exact nmem u3 u4 u4 u1 ⟨u34, u13.symm⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨nmem u2 u3 u3 u4 ⟨u23, u24⟩,
            nmem u2 u3 u4 u1 ⟨u24, u12.symm⟩⟩
        · simp only [mem_insert, mem_singleton, not_or]
          exact ⟨nmem u1 u2 u2 u3 ⟨u12, u13⟩,
            nmem u1 u2 u3 u4 ⟨u13, u14⟩,
            (nmem u4 u1 u1 u2 ⟨u14.symm, u24.symm⟩).symm⟩
      have class_r (x : Finset α × Finset α) (hx : x ∈ M2) :
          ∃ S : Finset (Finset α), S ⊆ Q.powersetCard 2 ∧ S.card = 4 ∧
          ∀ e ∈ S, c (insert a e) = c x.1 := by
        obtain ⟨u1, u2, u3, u4, hQu, hx1, hx2, hmA, hmB⟩ := pair_cyc x hx
        obtain ⟨u12, u13, u14, u23, u24, u34⟩ := distinct4 (hQu ▸ Q4)
        have mk_mem (x y : α) (hxQ : x ∈ Q) (hyQ : y ∈ Q) (hxy : x ≠ y) :
            ({x, y} : Finset α) ∈ Q.powersetCard 2 :=
          mem_powersetCard.mpr ⟨insert_subset hxQ (singleton_subset_iff.mpr hyQ), card_pair hxy⟩
        have hu1Q : u1 ∈ Q := by rw [hQu]; simp
        have hu2Q : u2 ∈ Q := by rw [hQu]; simp
        have hu3Q : u3 ∈ Q := by rw [hQu]; simp
        have hu4Q : u4 ∈ Q := by rw [hQu]; simp
        refine ⟨{{u1, u2}, {u2, u3}, {u3, u4}, {u4, u1}}, ?_, h4_eq u1 u2 u3 u4 hQu, ?_⟩
        · intro e he
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · exact mk_mem u1 u2 hu1Q hu2Q u12
          · exact mk_mem u2 u3 hu2Q hu3Q u23
          · exact mk_mem u3 u4 hu3Q hu4Q u34
          · exact mk_mem u4 u1 hu4Q hu1Q u14.symm
        · intro e he
          have col2 := (mem_filter.mp hx).2.2.1
          have chA := (mem_filter.mp hmA).2.2.1
          have chB := (mem_filter.mp hmB).2.2.1
          simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl
          · rw [← hx1]
          · exact chA
          · rw [← hx2]; exact col2
          · exact chB
      obtain ⟨S0, S0sub, S0card, S0col⟩ := class_r x0 hx0
      have same_col : ∀ x ∈ M2, c x.1 = r0 := by
        intro x hx
        obtain ⟨S1, S1sub, S1card, S1col⟩ := class_r x hx
        by_contra hne_col
        have disj : Disjoint S0 S1 := by
          rw [disjoint_left]
          intro e he0 he1
          exact hne_col ((S1col e he1).symm.trans (S0col e he0))
        have le6 := card_le_card (union_subset S0sub S1sub)
        rw [card_union_of_disjoint disj, S0card, S1card, card_powersetCard, Q4, show Nat.choose 4 2 = 6 by decide] at le6
        omega
      let S := (Q.powersetCard 2).filter (fun e => c (insert a e) = r0)
      have Scard : S.card ≤ 4 := class_le_four X c edges ha hQ r0
      refine le_trans (card_le_card_of_injOn (fun x => x.1.erase a) ?_ ?_) Scard
      · intro x hx
        obtain ⟨hxP, _, _, _, _, _⟩ := mem_filter.mp hx
        obtain ⟨hx1, _⟩ := mem_product.mp hxP
        obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
        have un := (mem_filter.mp hx).2.2.2.2.1
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
        · intro z hz
          obtain ⟨az, zx1⟩ := mem_erase.mp hz
          have zin : z ∈ insert a Q := un ▸ mem_union_left _ zx1
          rcases mem_insert.mp zin with rfl | zQ
          · exact (az rfl).elim
          · exact zQ
        · rw [card_erase_of_mem ax1, (mem_powersetCard.mp hx1_3).2]
        · rw [insert_erase ax1]
          exact same_col x hx
      · intro x hx y hy heq
        dsimp only at heq
        have unx := (mem_filter.mp hx).2.2.2.2.1
        have uny := (mem_filter.mp hy).2.2.2.2.1
        have ax1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).2
        have ax2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).2
        have ay1 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).2
        have ay2 := (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).2
        have i1x := (mem_filter.mp hx).2.2.2.1
        have i1y := (mem_filter.mp hy).2.2.2.1
        have x1eq : x.1 = y.1 := by rw [← insert_erase ax1, heq, insert_erase ay1]
        have x2eq_era : x.2.erase a = Q \ (x.1.erase a) := by
          ext z
          simp only [mem_erase, mem_sdiff]
          constructor
          · rintro ⟨za, zx2⟩
            refine ⟨?_, ?_⟩
            · have : z ∈ insert a Q := unx ▸ mem_union_right _ zx2
              rcases mem_insert.mp this with rfl | zQ
              · exact (za rfl).elim
              · exact zQ
            · rintro ⟨_, zx1⟩
              have zin : z ∈ (x.1 ∩ x.2).erase a := mem_erase.mpr ⟨za, mem_inter.mpr ⟨zx1, zx2⟩⟩
              have e0 : ((x.1 ∩ x.2).erase a).card = 0 := by
                rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), i1x]
              exact absurd zin (card_eq_zero.mp e0 ▸ notMem_empty _)
          · rintro ⟨zQ, hzx1⟩
            have zin : z ∈ x.1 ∪ x.2 := unx.symm ▸ mem_insert_of_mem zQ
            have za : z ≠ a := fun e => anQ (e ▸ zQ)
            rcases mem_union.mp zin with zx1 | zx2
            · exact (hzx1 ⟨za, zx1⟩).elim
            · exact ⟨za, zx2⟩
        have y2eq_era : y.2.erase a = Q \ (y.1.erase a) := by
          ext z
          simp only [mem_erase, mem_sdiff]
          constructor
          · rintro ⟨za, zy2⟩
            refine ⟨?_, ?_⟩
            · have : z ∈ insert a Q := uny ▸ mem_union_right _ zy2
              rcases mem_insert.mp this with rfl | zQ
              · exact (za rfl).elim
              · exact zQ
            · rintro ⟨_, zy1⟩
              have zin : z ∈ (y.1 ∩ y.2).erase a := mem_erase.mpr ⟨za, mem_inter.mpr ⟨zy1, zy2⟩⟩
              have e0 : ((y.1 ∩ y.2).erase a).card = 0 := by
                rw [card_erase_of_mem (mem_inter.mpr ⟨ay1, ay2⟩), i1y]
              exact absurd zin (card_eq_zero.mp e0 ▸ notMem_empty _)
          · rintro ⟨zQ, hzy1⟩
            have zin : z ∈ y.1 ∪ y.2 := uny.symm ▸ mem_insert_of_mem zQ
            have za : z ≠ a := fun e => anQ (e ▸ zQ)
            rcases mem_union.mp zin with zy1 | zy2
            · exact (hzy1 ⟨za, zy1⟩).elim
            · exact ⟨za, zy2⟩
        have x2eq : x.2 = y.2 := by
          rw [← insert_erase ax2, ← insert_erase ay2, x2eq_era, y2eq_era, heq]
        exact Prod.ext x1eq x2eq
    · dsimp only [M2] at hne ⊢
      rw [not_nonempty_iff_eq_empty.mp hne, card_empty]; omega
  · rintro ⟨x, hx⟩
    obtain ⟨b₁, b₂, b₃, b₄, Qeq, hx1, hx2, hm1, hm2⟩ := pair_cyc x hx
    have col2 := (mem_filter.mp hx).2.2.1
    have ch1 := (mem_filter.mp hm1).2.2.1
    have ch2 := (mem_filter.mp hm2).2.2.1
    refine ⟨c x.1, b₁, b₂, b₃, b₄, Qeq, ?_, ?_, ?_, ?_⟩
    · rw [← hx1]
    · exact ch1
    · rw [← hx2]; exact col2
    · exact ch2

lemma vertex_bounds_both (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    {a : α} (ha : a ∈ X) (Ea : Finset (Finset α)) (p q : Finset α → Finset α)
    (pair : ∀ Y ∈ Ea, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
      c (p Y) = c (q Y) ∧ p Y ∩ q Y = {a} ∧ p Y ∪ q Y = Y)
    (clean : ∀ Y ∈ Ea, ¬ ∃ d ∈ (X.powersetCard 4).filter
      (fun Q => ∃ s t : Finset α, s ∈ Q.powersetCard 3 ∧ t ∈ Q.powersetCard 3 ∧ s ≠ t ∧ c t = c s), d ⊆ Y) :
    let Ga := (X.powersetCard 3).filter (a ∈ ·)
    let Aa := ∑ g ∈ Ga, (Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card
    let Sa := ∑ g ∈ Ga, ((Ga.filter (fun q => c q = c g)).card - 1)
    let tri_a := (Ga.filter (fun g => 2 ≤ (Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
      ¬ ∃ w₁ ∈ Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
        ∃ w₂ ∈ Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
          w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card
    let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    2 * Ea.card + Aa ≤ Sa ∧
    2 * Ea.card + 2 * Aa ≤ Sa + 630 + tri_a ∧
    2 * Ea.card + 3 * Aa ≤ Sa + 1260 + 2 * tri_a + 4 * Ia := by
  dsimp only
  let Ia := (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
    Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
    c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
  let Ga := (X.powersetCard 3).filter (a ∈ ·)
  let nb (g : Finset α) := Ga.filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)
  let good := Ga.filter (fun g => 2 ≤ (nb g).card ∧
    ∃ w₁ ∈ nb g, ∃ w₂ ∈ nb g, w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
  let tri := Ga.filter (fun g => 2 ≤ (nb g).card ∧
    ¬ ∃ w₁ ∈ nb g, ∃ w₂ ∈ nb g, w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
  let Ba := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 1)
  let A_set := (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  let W := Ba.filter (fun x => ∃ h ∈ Ga, h ∈ nb x.1 ∧ h ∈ nb x.2)
  have A_eq : ∑ g ∈ Ga, (nb g).card = A_set.card := by
    rw [card_filter_prod Ga Ga (fun g w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)]
  have S_split : Ba.card + A_set.card = ∑ g ∈ Ga, ((Ga.filter (fun q => c q = c g)).card - 1) := by
    have all_eq : ((Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card =
        ∑ g ∈ Ga, ((Ga.filter (fun q => c q = c g)).card - 1) := by
      rw [card_filter_prod Ga Ga (fun g q => q ≠ g ∧ c q = c g)]
      apply sum_congr rfl
      intro g hg
      have eq : Ga.filter (fun q => q ≠ g ∧ c q = c g) = (Ga.filter (fun q => c q = c g)).erase g := by
        ext q; simp only [mem_filter, mem_erase]; tauto
      have hg' : g ∈ Ga.filter (fun q => c q = c g) := mem_filter.mpr ⟨hg, rfl⟩
      rw [eq, card_erase_of_mem hg']
    rw [← all_eq]
    have part : ∀ x ∈ (Ga ×ˢ Ga).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1),
        (x.1 ∩ x.2).card = 1 ∨ (x.1 ∩ x.2).card = 2 := by
      intro x hx
      obtain ⟨hxP, ne, _⟩ := mem_filter.mp hx
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
      obtain ⟨hx2_3, ax2⟩ := mem_filter.mp hx2
      have pos : 1 ≤ (x.1 ∩ x.2).card := card_pos.mpr ⟨a, mem_inter.mpr ⟨ax1, ax2⟩⟩
      have lt3 : (x.1 ∩ x.2).card < 3 := by
        by_contra! h
        have s1 : x.1 ∩ x.2 = x.1 := eq_of_subset_of_card_le inter_subset_left
          (by rw [(mem_powersetCard.mp hx1_3).2]; exact h)
        have s2 : x.1 ∩ x.2 = x.2 := eq_of_subset_of_card_le inter_subset_right
          (by rw [(mem_powersetCard.mp hx2_3).2]; exact h)
        exact ne (s2.symm.trans s1)
      omega
    have disj : Disjoint Ba A_set := by
      rw [disjoint_left]
      intro x hxB hxA
      have h1 := (mem_filter.mp hxB).2.2.2
      have h2 := (mem_filter.mp hxA).2.2.2
      omega
    rw [← card_union_of_disjoint disj]
    congr 1
    ext x
    simp only [Ba, A_set, mem_union, mem_filter]
    constructor
    · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      rcases part x (mem_filter.mpr ⟨h1, h2, h3⟩) with h | h
      · left; exact ⟨h1, h2, h3, h⟩
      · right; exact ⟨h1, h2, h3, h⟩
  have E_W_disj : 2 * Ea.card + W.card ≤ Ba.card := by
    let E1_img := Ea.image (fun Y => (p Y, q Y))
    let E2_img := Ea.image (fun Y => (q Y, p Y))
    have memB : ∀ Y ∈ Ea, (p Y, q Y) ∈ Ba ∧ (q Y, p Y) ∈ Ba := by
      intro Y hY
      obtain ⟨p3, q3, col, i1, _⟩ := pair Y hY
      have ap : a ∈ p Y := by rw [← singleton_subset_iff, ← i1]; exact inter_subset_left
      have aq : a ∈ q Y := by rw [← singleton_subset_iff, ← i1]; exact inter_subset_right
      have pq : p Y ≠ q Y := by
        intro e
        have c1 := congrArg Finset.card i1
        rw [e, inter_self, (mem_powersetCard.mp q3).2, card_singleton] at c1
        omega
      have i1' : (p Y ∩ q Y).card = 1 := by rw [i1, card_singleton]
      have i1'' : (q Y ∩ p Y).card = 1 := by rw [inter_comm, i1']
      exact ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨p3, ap⟩, mem_filter.mpr ⟨q3, aq⟩⟩,
        pq.symm, col.symm, i1'⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨q3, aq⟩, mem_filter.mpr ⟨p3, ap⟩⟩,
          pq, col, i1''⟩⟩
    have c1 : E1_img.card = Ea.card := by
      apply card_image_of_injOn
      intro Y hY Y' hY' h
      have h' := Prod.ext_iff.mp h
      dsimp only at h'
      rw [← (pair Y hY).2.2.2.2, ← (pair Y' hY').2.2.2.2, h'.1, h'.2]
    have c2 : E2_img.card = Ea.card := by
      apply card_image_of_injOn
      intro Y hY Y' hY' h
      have h' := Prod.ext_iff.mp h
      dsimp only at h'
      rw [← (pair Y hY).2.2.2.2, ← (pair Y' hY').2.2.2.2, h'.1, h'.2]
    have d12 : Disjoint E1_img E2_img := by
      rw [disjoint_left]
      intro x hx1 hx2
      obtain ⟨Y1, hY1, rfl⟩ := mem_image.mp hx1
      obtain ⟨Y2, hY2, h2⟩ := mem_image.mp hx2
      have h2' := Prod.ext_iff.mp h2
      dsimp only at h2'
      have un : Y1 = Y2 := by
        rw [← (pair Y1 hY1).2.2.2.2, ← (pair Y2 hY2).2.2.2.2, ← h2'.1, ← h2'.2, union_comm]
      subst un
      have pne := (mem_filter.mp (memB Y1 hY1).1).2.1
      exact pne h2'.1
    have not_W : ∀ x ∈ E1_img ∪ E2_img, x ∉ W := by
      intro x hx hW
      obtain ⟨_, h, hhG, hh1, hh2⟩ := mem_filter.mp hW
      have hw1 : h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 := (mem_filter.mp hh1).2
      have hw2 : h ≠ x.2 ∧ c h = c x.2 ∧ (x.2 ∩ h).card = 2 := (mem_filter.mp hh2).2
      have h_sub_un : h ⊆ x.1 ∪ x.2 := by
        have ax1 : a ∈ x.1 := (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).2
        have ax2 : a ∈ x.2 := (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).2).2
        have ah : a ∈ h := (mem_filter.mp hhG).2
        have p1 : 0 < ((x.1 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ah⟩), hw1.2.2]; decide
        have p2 : 0 < ((x.2 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax2, ah⟩), hw2.2.2]; decide
        obtain ⟨u, hu⟩ := card_pos.mp p1
        obtain ⟨v, hv⟩ := card_pos.mp p2
        have uv : u ≠ v := by
          intro e; subst e
          have i1x : (x.1 ∩ x.2).card = 1 := (mem_filter.mp (mem_filter.mp hW).1).2.2.2
          have uin : u ∈ (x.1 ∩ x.2).erase a := mem_erase.mpr ⟨(mem_erase.mp hu).1,
            mem_inter.mpr ⟨(mem_inter.mp (mem_erase.mp hu).2).1, (mem_inter.mp (mem_erase.mp hv).2).1⟩⟩
          have e0 : (x.1 ∩ x.2).erase a = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), i1x])
          rw [e0] at uin; exact absurd uin (notMem_empty _)
        have auv : ({a, u, v} : Finset α) ⊆ h := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact ah
          · exact (mem_inter.mp (mem_erase.mp hu).2).2
          · exact (mem_inter.mp (mem_erase.mp hv).2).2
        have h3 := (mem_powersetCard.mp (mem_filter.mp hhG).1).2
        have eqh : h = {a, u, v} := (eq_of_subset_of_card_le auv (by rw [card_eq_three.mpr
          ⟨a, u, v, (mem_erase.mp hu).1.symm, (mem_erase.mp hv).1.symm, uv, rfl⟩, h3])).symm
        rw [eqh]
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_union_left _ ax1
        · exact mem_union_left _ (mem_inter.mp (mem_erase.mp hu).2).1
        · exact mem_union_right _ (mem_inter.mp (mem_erase.mp hv).2).1
      have bad4 : (x.1 ∪ h).card = 4 := by
        have cx1 := (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).1).2
        have ch := (mem_powersetCard.mp (mem_filter.mp hhG).1).2
        have cu := card_union_add_card_inter x.1 h
        omega
      have badX : x.1 ∪ h ⊆ X := union_subset
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).1).1
        (mem_powersetCard.mp (mem_filter.mp hhG).1).1
      have x1sub : x.1 ∈ (x.1 ∪ h).powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_left,
        (mem_powersetCard.mp (mem_filter.mp (mem_product.mp (mem_filter.mp (mem_filter.mp hW).1).1).1).1).2⟩
      have hsub2 : h ∈ (x.1 ∪ h).powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_right,
        (mem_powersetCard.mp (mem_filter.mp hhG).1).2⟩
      have inD : x.1 ∪ h ∈ (X.powersetCard 4).filter
          (fun Q => ∃ s t : Finset α, s ∈ Q.powersetCard 3 ∧ t ∈ Q.powersetCard 3 ∧ s ≠ t ∧ c t = c s) :=
        mem_filter.mpr ⟨mem_powersetCard.mpr ⟨badX, bad4⟩, x.1, h, x1sub, hsub2, hw1.1.symm, hw1.2.1⟩
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨Y, hY, heq⟩ := mem_image.mp hx
        have subY : x.1 ∪ h ⊆ Y := by
          have : Y = x.1 ∪ x.2 := by rw [← (Prod.ext_iff.mp heq).1, ← (Prod.ext_iff.mp heq).2, (pair Y hY).2.2.2.2]
          rw [this]; exact union_subset subset_union_left h_sub_un
        exact clean Y hY ⟨x.1 ∪ h, inD, subY⟩
      · obtain ⟨Y, hY, heq⟩ := mem_image.mp hx
        have subY : x.1 ∪ h ⊆ Y := by
          have : Y = x.1 ∪ x.2 := by rw [← (Prod.ext_iff.mp heq).1, ← (Prod.ext_iff.mp heq).2, union_comm, (pair Y hY).2.2.2.2]
          rw [this]; exact union_subset subset_union_left h_sub_un
        exact clean Y hY ⟨x.1 ∪ h, inD, subY⟩
    have dW : Disjoint (E1_img ∪ E2_img) W := by
      rw [disjoint_left]; exact fun x hx => not_W x hx
    have subB : (E1_img ∪ E2_img) ∪ W ⊆ Ba := by
      refine union_subset (union_subset ?_ ?_) (filter_subset _ _)
      · intro x hx; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hx; exact (memB Y hY).1
      · intro x hx; obtain ⟨Y, hY, rfl⟩ := mem_image.mp hx; exact (memB Y hY).2
    have leB := card_le_card subB
    rw [card_union_of_disjoint dW, card_union_of_disjoint d12, c1, c2] at leB
    omega
  have A_bound : ∑ g ∈ Ga, (nb g).card ≤ 630 + good.card + tri.card := by
    have step : ∀ g ∈ Ga, (nb g).card ≤ 1 + (if g ∈ good then 1 else 0) + (if g ∈ tri then 1 else 0) := by
      intro g hg
      have d2 := adj_at_deg_le_two X c edges ha hg
      by_cases h2 : 2 ≤ (nb g).card
      · by_cases hgood : ∃ w₁ ∈ nb g, ∃ w₂ ∈ nb g, w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2
        · have m1 : g ∈ good := mem_filter.mpr ⟨hg, h2, hgood⟩
          have m2 : g ∉ tri := fun ht => (mem_filter.mp ht).2.2 hgood
          rw [if_pos m1, if_neg m2]; omega
        · have m1 : g ∉ good := fun ht => hgood (mem_filter.mp ht).2.2
          have m2 : g ∈ tri := mem_filter.mpr ⟨hg, h2, hgood⟩
          rw [if_neg m1, if_pos m2]; omega
      · have m1 : g ∉ good := fun ht => h2 (mem_filter.mp ht).2.1
        have m2 : g ∉ tri := fun ht => h2 (mem_filter.mp ht).2.1
        rw [if_neg m1, if_neg m2]; omega
    have s := sum_le_sum step
    simp only [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter] at s
    rw [Gv_card X hX ha] at s
    have eq_good : Ga.filter (· ∈ good) = good := by
      ext g; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
    have eq_tri : Ga.filter (· ∈ tri) = tri := by
      ext g; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
    rw [eq_good, eq_tri] at s
    exact s
  have mid_count : 2 * good.card ≤ W.card + (W.filter (fun x =>
      2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧
        h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card ∧
      good.card ≤ W.card := by
    let bridges := (Ga ×ˢ (Ga ×ˢ Ga)).filter (fun t => t.1 ∈ good ∧ t.2.1 ∈ nb t.1 ∧ t.2.2 ∈ nb t.1 ∧
      t.2.1 ≠ t.2.2 ∧ (t.2.1 ∩ t.2.2).card ≠ 2)
    have two_good : 2 * good.card ≤ bridges.card := by
      have step : ∀ h ∈ good, 2 ≤ ((Ga ×ˢ Ga).filter (fun p => p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2)).card := by
        intro h hh
        obtain ⟨_, _, w₁, hw1, w₂, hw2, wne, wi⟩ := mem_filter.mp hh
        have m1 : w₁ ∈ Ga := (mem_filter.mp hw1).1
        have m2 : w₂ ∈ Ga := (mem_filter.mp hw2).1
        have p1 : (w₁, w₂) ∈ (Ga ×ˢ Ga).filter (fun p => p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨m1, m2⟩, hw1, hw2, wne, wi⟩
        have p2 : (w₂, w₁) ∈ (Ga ×ˢ Ga).filter (fun p => p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨m2, m1⟩, hw2, hw1, wne.symm, by rwa [inter_comm]⟩
        exact one_lt_card.mpr ⟨(w₁, w₂), p1, (w₂, w₁), p2, fun e => wne (Prod.ext_iff.mp e).1⟩
      have s := sum_le_sum step
      rw [sum_const, smul_eq_mul, mul_comm] at s
      refine s.trans (le_of_eq ?_)
      have ex := card_filter_prod Ga (Ga ×ˢ Ga) (fun h p => h ∈ good ∧ p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2)
      rw [ex, ← sum_filter_add_sum_filter_not Ga (· ∈ good)]
      have z : ∑ h ∈ Ga.filter (· ∉ good), ((Ga ×ˢ Ga).filter (fun p => h ∈ good ∧ p.1 ∈ nb h ∧ p.2 ∈ nb h ∧ p.1 ≠ p.2 ∧ (p.1 ∩ p.2).card ≠ 2)).card = 0 := by
        apply sum_eq_zero; intro h hh; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
        intro p _ ht; exact (mem_filter.mp hh).2 ht.1
      rw [z, add_zero]
      have eqg : Ga.filter (· ∈ good) = good := by
        ext g; simp only [mem_filter]; exact ⟨And.right, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [eqg]
      apply sum_congr rfl
      intro h hh
      congr 1; ext p; simp only [mem_filter]; exact ⟨fun k => ⟨k.1, hh, k.2⟩, fun k => ⟨k.1, k.2.2⟩⟩
    have proj_sub : ∀ t ∈ bridges, t.2 ∈ W := by
      intro t ht
      obtain ⟨htP, hgood, hw1, hw2, wne, wi⟩ := mem_filter.mp ht
      obtain ⟨ht1, ht2⟩ := mem_product.mp htP
      obtain ⟨tw1, tw2⟩ := mem_product.mp ht2
      obtain ⟨_, _, ch1, _⟩ := mem_filter.mp hw1
      obtain ⟨_, _, ch2, _⟩ := mem_filter.mp hw2
      have i1 : (t.2.1 ∩ t.2.2).card = 1 := by
        have ax1 := (mem_filter.mp tw1).2
        have ax2 := (mem_filter.mp tw2).2
        have pos := card_pos.mpr ⟨a, mem_inter.mpr ⟨ax1, ax2⟩⟩
        have lt3 : (t.2.1 ∩ t.2.2).card < 3 := by
          by_contra! k
          have s1 := eq_of_subset_of_card_le inter_subset_left (by rw [(mem_powersetCard.mp (mem_filter.mp tw1).1).2]; exact k)
          have s2 := eq_of_subset_of_card_le inter_subset_right (by rw [(mem_powersetCard.mp (mem_filter.mp tw2).1).2]; exact k)
          exact wne (s1.symm.trans s2)
        omega
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht2, wne.symm, ch2.trans ch1.symm, i1⟩, t.1, ht1, ?_, ?_⟩
      · obtain ⟨hne1, hcol1, hi1⟩ := (mem_filter.mp hw1).2
        exact mem_filter.mpr ⟨ht1, hne1.symm, hcol1.symm, by rwa [inter_comm]⟩
      · obtain ⟨hne2, hcol2, hi2⟩ := (mem_filter.mp hw2).2
        exact mem_filter.mpr ⟨ht1, hne2.symm, hcol2.symm, by rwa [inter_comm]⟩
    let fib (x : Finset α × Finset α) := bridges.filter (fun t => t.2 = x)
    have fib_eq : bridges.card = ∑ x ∈ W, (fib x).card := by
      have sub : bridges ⊆ W.biUnion fib := by
        intro t ht
        exact mem_biUnion.mpr ⟨t.2, proj_sub t ht, mem_filter.mpr ⟨ht, rfl⟩⟩
      have eq : bridges = W.biUnion fib := Subset.antisymm sub (biUnion_subset.mpr fun x _ => filter_subset _ _)
      rw [eq, card_biUnion]
      intro x _ y _ hxy
      dsimp only [Function.onFun]
      rw [disjoint_left]
      intro t hx hy
      exact hxy ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)
    have fib_le_two : ∀ x ∈ W, (fib x).card ≤ 2 := by
      intro x hx
      let mids := Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)
      have inj : (fib x).card ≤ mids.card := by
        apply card_le_card_of_injOn Prod.fst
        · intro t ht
          obtain ⟨htb, htx⟩ := mem_filter.mp ht
          obtain ⟨htP, _, hw1, hw2, _, _⟩ := mem_filter.mp htb
          obtain ⟨ht1, _⟩ := mem_product.mp htP
          obtain ⟨h1n, h1c, h1i⟩ := (mem_filter.mp hw1).2
          obtain ⟨h2n, h2c, h2i⟩ := (mem_filter.mp hw2).2
          dsimp only [mids]
          rw [← htx]
          exact mem_filter.mpr ⟨ht1, h1n.symm, h1c.symm, by rw [inter_comm]; exact h1i,
            h2n.symm, by rw [inter_comm]; exact h2i⟩
        · intro t1 ht1 t2 ht2 eq
          exact Prod.ext eq ((mem_filter.mp ht1).2.trans (mem_filter.mp ht2).2.symm)
      refine inj.trans ?_
      obtain ⟨hxB, _⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, xi1⟩ := mem_filter.mp hxB
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
      obtain ⟨hx2_3, ax2⟩ := mem_filter.mp hx2
      have x1X := (mem_powersetCard.mp hx1_3).1
      have x2X := (mem_powersetCard.mp hx2_3).1
      have cx1 : (x.1.erase a).card = 2 := by rw [card_erase_of_mem ax1, (mem_powersetCard.mp hx1_3).2]
      obtain ⟨u, v, uv, huv⟩ := card_eq_two.mp cx1
      have side_one (s : α) (hs : s ∈ x.1.erase a) :
          (mids.filter (fun h => s ∈ h)).card ≤ 1 := by
        have sX : s ∈ X := x1X (erase_subset _ _ hs)
        have as : a ≠ s := (mem_erase.mp hs).1.symm
        have B2 : ({a, s} : Finset α).card = 2 := card_pair as
        have BX : ({a, s} : Finset α) ⊆ X := insert_subset ha (singleton_subset_iff.mpr sX)
        have ef := edge_fiber X {a, s} c (c x.1) B2 (edges _ BX B2 (c x.1))
        have x1in : x.1 ∈ ((X.powersetCard 3).filter ({a, s} ⊆ ·)).filter (fun T => c T = c x.1) := by
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨hx1_3, ?_⟩, rfl⟩
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact ax1
          · rw [mem_singleton.mp hz]; exact erase_subset _ _ hs
        have sub : mids.filter (fun h => s ∈ h) ⊆
            (((X.powersetCard 3).filter ({a, s} ⊆ ·)).filter (fun T => c T = c x.1)).erase x.1 := by
          intro h hh
          obtain ⟨hhm, sh⟩ := mem_filter.mp hh
          obtain ⟨hhG, hne, hcol, _, _, _⟩ := mem_filter.mp hhm
          obtain ⟨hh3, ah⟩ := mem_filter.mp hhG
          refine mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_filter.mpr ⟨hh3, ?_⟩, hcol⟩⟩
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact ah
          · rwa [mem_singleton.mp hz]
        have le1 := card_le_card sub
        rw [card_erase_of_mem x1in] at le1
        omega
      have sub2 : mids ⊆ mids.filter (fun h => u ∈ h) ∪ mids.filter (fun h => v ∈ h) := by
        intro h hh
        obtain ⟨hhG, _, _, hi1, _, _⟩ := mem_filter.mp hh
        have ah := (mem_filter.mp hhG).2
        have pos : 0 < ((x.1 ∩ h).erase a).card := by rw [card_erase_of_mem (mem_inter.mpr ⟨ax1, ah⟩), hi1]; decide
        obtain ⟨z, hz⟩ := card_pos.mp pos
        have zg : z ∈ x.1.erase a := mem_erase.mpr ⟨(mem_erase.mp hz).1, (mem_inter.mp (mem_erase.mp hz).2).1⟩
        rw [huv] at zg
        rcases mem_insert.mp zg with rfl | zg
        · exact mem_union_left _ (mem_filter.mpr ⟨hh, (mem_inter.mp (mem_erase.mp hz).2).2⟩)
        · rw [mem_singleton.mp zg] at hz
          exact mem_union_right _ (mem_filter.mpr ⟨hh, (mem_inter.mp (mem_erase.mp hz).2).2⟩)
      have s1 := side_one u (by rw [huv]; simp)
      have s2 := side_one v (by rw [huv]; simp)
      exact (card_le_card sub2).trans ((card_union_le _ _).trans (by omega))
    have step1 : ∀ x ∈ W, (fib x).card ≤ 2 := fib_le_two
    have step2 : ∀ x ∈ W, (fib x).card ≤ 1 + if 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
        (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card then 1 else 0 := by
      intro x hx
      have f2 := fib_le_two x hx
      split_ifs with h
      · exact f2
      · by_contra! h1
        have exact2 : (fib x).card = 2 := by omega
        obtain ⟨t₁, ht₁, t₂, ht₂, tne⟩ := one_lt_card.mp (by omega : 1 < (fib x).card)
        have m1 : t₁.1 ∈ Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2) := by
          obtain ⟨htb, htx⟩ := mem_filter.mp ht₁
          obtain ⟨htP, _, hw1, hw2, _, _⟩ := mem_filter.mp htb
          obtain ⟨ht1, _⟩ := mem_product.mp htP
          obtain ⟨h1n, h1c, h1i⟩ := (mem_filter.mp hw1).2
          obtain ⟨h2n, h2c, h2i⟩ := (mem_filter.mp hw2).2
          rw [← htx]
          exact mem_filter.mpr ⟨ht1, h1n.symm, h1c.symm, by rw [inter_comm]; exact h1i,
            h2n.symm, by rw [inter_comm]; exact h2i⟩
        have m2 : t₂.1 ∈ Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2) := by
          obtain ⟨htb, htx⟩ := mem_filter.mp ht₂
          obtain ⟨htP, _, hw1, hw2, _, _⟩ := mem_filter.mp htb
          obtain ⟨ht1, _⟩ := mem_product.mp htP
          obtain ⟨h1n, h1c, h1i⟩ := (mem_filter.mp hw1).2
          obtain ⟨h2n, h2c, h2i⟩ := (mem_filter.mp hw2).2
          rw [← htx]
          exact mem_filter.mpr ⟨ht1, h1n.symm, h1c.symm, by rw [inter_comm]; exact h1i,
            h2n.symm, by rw [inter_comm]; exact h2i⟩
        have fne : t₁.1 ≠ t₂.1 := fun e => tne (Prod.ext e ((mem_filter.mp ht₁).2.trans (mem_filter.mp ht₂).2.symm))
        exact h (one_lt_card.mpr ⟨t₁.1, m1, t₂.1, m2, fne⟩)
    have b1 : bridges.card ≤ 2 * W.card := by
      rw [fib_eq]
      calc ∑ x ∈ W, (fib x).card ≤ ∑ _x ∈ W, 2 := sum_le_sum step1
        _ = 2 * W.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have b2 : bridges.card ≤ W.card + (W.filter (fun x =>
        2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧ (x.1 ∩ h).card = 2 ∧
          h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card := by
      rw [fib_eq]
      calc ∑ x ∈ W, (fib x).card ≤ ∑ x ∈ W, (1 + if 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
            (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card then 1 else 0) := sum_le_sum step2
        _ = W.card + (W.filter (fun x => 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
            (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
    omega
  have two_mid_bound : (W.filter (fun x => 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
      (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)).card ≤ 4 * Ia := by
    let Cyc := ((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)
    let W2 := W.filter (fun x => 2 ≤ (Ga.filter (fun h => h ≠ x.1 ∧ c h = c x.1 ∧
      (x.1 ∩ h).card = 2 ∧ h ≠ x.2 ∧ (x.2 ∩ h).card = 2)).card)
    have fiber : ∀ x ∈ W2, ((x.1 ∪ x.2).erase a) ∈ Cyc ∧
        x ∈ (Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧ (z.1 ∩ z.2).card = 1 ∧
          z.1 ∪ z.2 = insert a ((x.1 ∪ x.2).erase a) ∧
          2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
            h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card) := by
      intro x hx
      obtain ⟨hxW, hx2⟩ := mem_filter.mp hx
      obtain ⟨hxB, _⟩ := mem_filter.mp hxW
      obtain ⟨hxP, xne, xcol, xi1⟩ := mem_filter.mp hxB
      obtain ⟨hx1, hx2'⟩ := mem_product.mp hxP
      obtain ⟨hx1_3, ax1⟩ := mem_filter.mp hx1
      obtain ⟨hx2_3, ax2⟩ := mem_filter.mp hx2'
      have aun : a ∈ x.1 ∪ x.2 := mem_union_left _ ax1
      have cQ : ((x.1 ∪ x.2).erase a).card = 4 := by
        rw [card_erase_of_mem aun]
        have cu := card_union_add_card_inter x.1 x.2
        rw [(mem_powersetCard.mp hx1_3).2, (mem_powersetCard.mp hx2_3).2, xi1] at cu
        omega
      have Qsub : (x.1 ∪ x.2).erase a ⊆ X.erase a := by
        intro z hz
        obtain ⟨az, zun⟩ := mem_erase.mp hz
        refine mem_erase.mpr ⟨az, ?_⟩
        rcases mem_union.mp zun with zx1 | zx2
        · exact (mem_powersetCard.mp hx1_3).1 zx1
        · exact (mem_powersetCard.mp hx2_3).1 zx2
      have hQ : (x.1 ∪ x.2).erase a ∈ (X.erase a).powersetCard 4 := mem_powersetCard.mpr ⟨Qsub, cQ⟩
      have hM2 := cyc_middles_le_four X c edges ha hQ
      have xin : x ∈ (Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧ (z.1 ∩ z.2).card = 1 ∧
          z.1 ∪ z.2 = insert a ((x.1 ∪ x.2).erase a) ∧
          2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
            h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card) :=
        mem_filter.mpr ⟨hxP, xne, xcol, xi1, (insert_erase aun).symm, hx2⟩
      exact ⟨mem_filter.mpr ⟨hQ, hM2.2 ⟨x, xin⟩⟩, xin⟩
    have subU : W2 ⊆ Cyc.biUnion (fun Q => (Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧
        (z.1 ∩ z.2).card = 1 ∧ z.1 ∪ z.2 = insert a Q ∧
        2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
          h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card)) := by
      intro x hx
      obtain ⟨h1, h2⟩ := fiber x hx
      exact mem_biUnion.mpr ⟨(x.1 ∪ x.2).erase a, h1, h2⟩
    refine (card_le_card subU).trans (card_biUnion_le.trans ?_)
    calc ∑ Q ∈ Cyc, ((Ga ×ˢ Ga).filter (fun z => z.2 ≠ z.1 ∧ c z.2 = c z.1 ∧
          (z.1 ∩ z.2).card = 1 ∧ z.1 ∪ z.2 = insert a Q ∧
          2 ≤ (Ga.filter (fun h => h ≠ z.1 ∧ c h = c z.1 ∧ (z.1 ∩ h).card = 2 ∧
            h ≠ z.2 ∧ (z.2 ∩ h).card = 2)).card)).card
        ≤ ∑ _Q ∈ Cyc, 4 := sum_le_sum fun Q hQ => (cyc_middles_le_four X c edges ha (mem_filter.mp hQ).1).1
      _ = 4 * Ia := by
        have hIa : Cyc.card = Ia := rfl
        rw [sum_const, smul_eq_mul, mul_comm, hIa]
  dsimp only [Ia, Ga, nb, good, tri, Ba, A_set, W] at *
  omega

lemma adj_upper (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card ≤ 22644 := by
  let A_set := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
    (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  let B_fib (B : Finset α) := A_set.filter (fun x => x.1 ∩ x.2 = B)
  have subU : A_set ⊆ (X.powersetCard 2).biUnion B_fib := by
    intro x hx
    obtain ⟨hxP, _, _, hi2⟩ := mem_filter.mp hx
    obtain ⟨hx1, _⟩ := mem_product.mp hxP
    exact mem_biUnion.mpr ⟨x.1 ∩ x.2, mem_powersetCard.mpr
      ⟨inter_subset_left.trans (mem_powersetCard.mp hx1).1, hi2⟩, mem_filter.mpr ⟨hx, rfl⟩⟩
  have c2 : (X.powersetCard 2).card = 666 := by rw [card_powersetCard, hX]; decide
  have perB : ∀ B ∈ X.powersetCard 2, (B_fib B).card ≤ 34 := by
    intro B hB
    obtain ⟨BX, B2⟩ := mem_powersetCard.mp hB
    let P_B := ((X \ B) ×ˢ (X \ B)).filter (fun p => p.2 ≠ p.1 ∧ c (insert p.2 B) = c (insert p.1 B))
    let S := (X \ B).filter (fun z => ∃ w ∈ X \ B, w ≠ z ∧ c (insert w B) = c (insert z B))
    have sub_img : B_fib B ⊆ P_B.image (fun p => (insert p.1 B, insert p.2 B)) := by
      intro x hx
      obtain ⟨hxA, hxint⟩ := mem_filter.mp hx
      obtain ⟨hxP, xne, xcol, _⟩ := mem_filter.mp hxA
      obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
      have Bsub1 : B ⊆ x.1 := hxint ▸ inter_subset_left
      have Bsub2 : B ⊆ x.2 := hxint ▸ inter_subset_right
      have c1 : (x.1 \ B).card = 1 := by rw [card_sdiff_of_subset Bsub1, (mem_powersetCard.mp hx1).2, B2]
      have c2 : (x.2 \ B).card = 1 := by rw [card_sdiff_of_subset Bsub2, (mem_powersetCard.mp hx2).2, B2]
      obtain ⟨z1, hz1⟩ := card_eq_one.mp c1
      obtain ⟨z2, hz2⟩ := card_eq_one.mp c2
      have z1m : z1 ∈ x.1 \ B := hz1 ▸ mem_singleton_self z1
      have z2m : z2 ∈ x.2 \ B := hz2 ▸ mem_singleton_self z2
      have z1XB : z1 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx1).1 (mem_sdiff.mp z1m).1, (mem_sdiff.mp z1m).2⟩
      have z2XB : z2 ∈ X \ B := mem_sdiff.mpr ⟨(mem_powersetCard.mp hx2).1 (mem_sdiff.mp z2m).1, (mem_sdiff.mp z2m).2⟩
      have eq1 : insert z1 B = x.1 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z1m).1; exact Bsub1 tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.1 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz1, mem_singleton] at this; exact this
      have eq2 : insert z2 B = x.2 := by
        ext t; simp only [mem_insert]
        constructor
        · rintro (rfl | tB); exact (mem_sdiff.mp z2m).1; exact Bsub2 tB
        · intro tx; by_cases tB : t ∈ B; right; exact tB
          left; have : t ∈ x.2 \ B := mem_sdiff.mpr ⟨tx, tB⟩; rw [hz2, mem_singleton] at this; exact this
      have zne : z2 ≠ z1 := fun e => xne (by rw [← eq1, ← eq2, e])
      exact mem_image.mpr ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨z1XB, z2XB⟩, zne,
        by rw [eq1, eq2]; exact xcol⟩, Prod.ext eq1 eq2⟩
    have inj : P_B.card ≤ S.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro p hp
        obtain ⟨hpP, pne, pcol⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        exact mem_filter.mpr ⟨hp1, p.2, hp2, pne, pcol⟩
      · intro p1 hp1 p2 hp2 heq
        obtain ⟨hp1P, p1ne, p1col⟩ := mem_filter.mp hp1
        obtain ⟨hp2P, p2ne, p2col⟩ := mem_filter.mp hp2
        obtain ⟨hp11, hp12⟩ := mem_product.mp hp1P
        obtain ⟨hp21, hp22⟩ := mem_product.mp hp2P
        by_contra hne
        have p12ne : p1.2 ≠ p2.2 := fun e => hne (Prod.ext heq e)
        have sub3 : ({p1.1, p1.2, p2.2} : Finset α) ⊆ (X \ B).filter (fun z => c (insert z B) = c (insert p1.1 B)) := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact mem_filter.mpr ⟨hp11, rfl⟩
          · exact mem_filter.mpr ⟨hp12, p1col⟩
          · exact mem_filter.mpr ⟨hp22, by rw [← heq] at p2col; exact p2col⟩
        have c3 := card_le_card sub3
        rw [card_eq_three.mpr ⟨p1.1, p1.2, p2.2, p1ne.symm, (heq ▸ p2ne.symm), p12ne, rfl⟩] at c3
        have := edges B BX B2 (c (insert p1.1 B))
        omega
    have S_even : 2 ∣ S.card := by
      let R := S.image (fun z => c (insert z B))
      have S_part : S = R.biUnion (fun r => S.filter (fun z => c (insert z B) = r)) := by
        ext z; simp only [R, mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hz => ⟨c (insert z B), ⟨z, hz, rfl⟩, hz, rfl⟩, fun ⟨_, _, hz, _⟩ => hz⟩
      have each2 : ∀ r ∈ R, (S.filter (fun z => c (insert z B) = r)).card = 2 := by
        intro r hr
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hr
        obtain ⟨hzXB, w, hwXB, wz, wcol⟩ := mem_filter.mp hz
        have hwS : w ∈ S := mem_filter.mpr ⟨hwXB, z, hzXB, wz.symm, wcol.symm⟩
        have sub2 : ({z, w} : Finset α) ⊆ S.filter (fun t => c (insert t B) = c (insert z B)) := by
          intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨hz, rfl⟩
          · rw [mem_singleton.mp ht]; exact mem_filter.mpr ⟨hwS, wcol⟩
        have sup2 : S.filter (fun t => c (insert t B) = c (insert z B)) ⊆
            (X \ B).filter (fun t => c (insert t B) = c (insert z B)) :=
          filter_subset_filter _ (filter_subset _ _)
        have le2 := (card_le_card sup2).trans (edges B BX B2 (c (insert z B)))
        have ge2 := card_le_card sub2
        rw [card_pair wz.symm] at ge2
        omega
      rw [S_part, card_biUnion]
      · rw [sum_congr rfl each2, sum_const, smul_eq_mul]; exact dvd_mul_left 2 _
      · intro r1 _ r2 _ hr12; dsimp only [Function.onFun]; rw [disjoint_left]; intro z hz1 hz2
        exact hr12 ((mem_filter.mp hz1).2.symm.trans (mem_filter.mp hz2).2)
    have Sle : S.card ≤ 35 := by
      refine (card_le_card (filter_subset _ _)).trans ?_
      rw [card_sdiff_of_subset BX, hX, B2]
    obtain ⟨k, hk⟩ := S_even
    exact (card_le_card sub_img).trans (card_image_le.trans (inj.trans (by omega)))
  refine (card_le_card subU).trans (card_biUnion_le.trans ?_)
  calc ∑ B ∈ X.powersetCard 2, (B_fib B).card
      ≤ ∑ _B ∈ X.powersetCard 2, 34 := sum_le_sum perB
    _ = 22644 := by rw [sum_const, c2, smul_eq_mul]

lemma adj_lower4 (X : Finset α) (c : Finset α → ℝ) :
    let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
    let D4 := ((X.powersetCard 4).filter (fun Q => 1 ≤ pairs Q)).card
    let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ pairs Q)).card
    let d3 := ((X.powersetCard 4).filter (fun Q => 6 ≤ pairs Q)).card
    2 * D4 + 2 * M + 2 * d3 ≤
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card := by
  dsimp only
  let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
  let A_set := (X.powersetCard 3 ×ˢ X.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  have subU : A_set ⊆ (X.powersetCard 4).biUnion (fun Q =>
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) := by
    intro x hx
    obtain ⟨hxP, xne, xcol, xi2⟩ := mem_filter.mp hx
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨x1X, x1_3⟩ := mem_powersetCard.mp hx1
    obtain ⟨x2X, x2_3⟩ := mem_powersetCard.mp hx2
    have cu := card_union_add_card_inter x.1 x.2
    refine mem_biUnion.mpr ⟨x.1 ∪ x.2, mem_powersetCard.mpr ⟨union_subset x1X x2X, by omega⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left, x1_3⟩,
      mem_powersetCard.mpr ⟨subset_union_right, x2_3⟩⟩, xne, xcol⟩
  have supU : (X.powersetCard 4).biUnion (fun Q =>
      ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1))) ⊆ A_set := by
    intro x hx
    obtain ⟨Q, hQ, hxQ⟩ := mem_biUnion.mp hx
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
    obtain ⟨hxP, xne, xcol⟩ := mem_filter.mp hxQ
    obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
    obtain ⟨x1Q, x1_3⟩ := mem_powersetCard.mp hx1
    obtain ⟨x2Q, x2_3⟩ := mem_powersetCard.mp hx2
    have cu := card_union_add_card_inter x.1 x.2
    have ule : (x.1 ∪ x.2).card ≤ 4 := (card_le_card (union_subset x1Q x2Q)).trans Q4.le
    have lt3 : (x.1 ∩ x.2).card < 3 := by
      by_contra! k
      have s1 := eq_of_subset_of_card_le inter_subset_left (by rw [x1_3]; exact k)
      have s2 := eq_of_subset_of_card_le inter_subset_right (by rw [x2_3]; exact k)
      exact xne (s2.symm.trans s1)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨x1Q.trans QX, x1_3⟩,
      mem_powersetCard.mpr ⟨x2Q.trans QX, x2_3⟩⟩, xne, xcol, by omega⟩
  have disj : Set.PairwiseDisjoint (↑(X.powersetCard 4) : Set (Finset α))
      (fun Q => (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)) := by
    intro Q1 hQ1 Q2 hQ2 hne
    dsimp only [Function.onFun]
    rw [disjoint_left]
    intro x hx1 hx2
    obtain ⟨hx1P, xne, _⟩ := mem_filter.mp hx1
    obtain ⟨hx2P, _, _⟩ := mem_filter.mp hx2
    obtain ⟨s1, t1⟩ := mem_product.mp hx1P
    obtain ⟨s2, t2⟩ := mem_product.mp hx2P
    have s1Q := (mem_powersetCard.mp s1).1; have t1Q := (mem_powersetCard.mp t1).1
    have s2Q := (mem_powersetCard.mp s2).1; have t2Q := (mem_powersetCard.mp t2).1
    have cu := card_union_add_card_inter x.1 x.2
    have c1 := (mem_powersetCard.mp s1).2; have c2 := (mem_powersetCard.mp t1).2
    have lt3 : (x.1 ∩ x.2).card < 3 := by
      by_contra! k
      exact xne ((eq_of_subset_of_card_le inter_subset_right (by rw [c2]; exact k)).symm.trans
        (eq_of_subset_of_card_le inter_subset_left (by rw [c1]; exact k)))
    have u4 : (x.1 ∪ x.2).card = 4 := by
      have := (card_le_card (union_subset s1Q t1Q)).trans (mem_powersetCard.mp hQ1).2.le
      omega
    have e1 : x.1 ∪ x.2 = Q1 := eq_of_subset_of_card_le (union_subset s1Q t1Q) (by rw [u4, (mem_powersetCard.mp hQ1).2])
    have e2 : x.1 ∪ x.2 = Q2 := eq_of_subset_of_card_le (union_subset s2Q t2Q) (by rw [u4, (mem_powersetCard.mp hQ2).2])
    exact hne (e1.symm.trans e2)
  have Aeq : A_set.card = ∑ Q ∈ X.powersetCard 4, pairs Q := by
    rw [Subset.antisymm subU supU, card_biUnion disj]
  rw [Aeq]
  have even_pairs : ∀ Q, 2 ∣ pairs Q := by
    intro Q
    let P := (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)
    have c1_sum : P.card = ∑ s ∈ Q.powersetCard 3, ((Q.powersetCard 3).filter (fun t => t ≠ s ∧ c t = c s)).card := by
      rw [card_filter_prod (Q.powersetCard 3) (Q.powersetCard 3) (fun s t => t ≠ s ∧ c t = c s)]
    have even_col : P.card = ∑ r ∈ (Q.powersetCard 3).image c,
        ((Q.powersetCard 3).filter (fun s => c s = r)).card *
        (((Q.powersetCard 3).filter (fun s => c s = r)).card - 1) := by
      rw [c1_sum]
      have partQ : Q.powersetCard 3 = ((Q.powersetCard 3).image c).biUnion
          (fun r => (Q.powersetCard 3).filter (fun s => c s = r)) := by
        ext s; simp only [mem_biUnion, mem_image, mem_filter]
        exact ⟨fun hs => ⟨c s, ⟨s, hs, rfl⟩, hs, rfl⟩, fun ⟨_, _, hs, _⟩ => hs⟩
      have disjQ : Set.PairwiseDisjoint (↑((Q.powersetCard 3).image c) : Set ℝ)
          (fun r => (Q.powersetCard 3).filter (fun s => c s = r)) := by
        intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro s h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      nth_rw 1 [partQ]
      rw [sum_biUnion disjQ]
      apply sum_congr rfl
      intro r _
      have eq_k : ∀ s ∈ (Q.powersetCard 3).filter (fun s => c s = r),
          ((Q.powersetCard 3).filter (fun t => t ≠ s ∧ c t = c s)).card =
          ((Q.powersetCard 3).filter (fun t => c t = r)).card - 1 := by
        intro s hs
        have hsr := (mem_filter.mp hs).2
        have e : (Q.powersetCard 3).filter (fun t => t ≠ s ∧ c t = c s) =
            ((Q.powersetCard 3).filter (fun t => c t = r)).erase s := by
          ext t; simp only [mem_filter, mem_erase]; rw [hsr]; tauto
        rw [e, card_erase_of_mem hs]
      rw [sum_congr rfl eq_k, sum_const, smul_eq_mul]
    change 2 ∣ P.card
    rw [even_col]
    apply Finset.dvd_sum
    intro r _
    rcases Nat.even_or_odd ((Q.powersetCard 3).filter (fun s => c s = r)).card with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]; exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
    · refine dvd_mul_of_dvd_right ⟨k, ?_⟩ _; rw [hk]; omega
  have term : ∀ Q ∈ X.powersetCard 4,
      (if 1 ≤ pairs Q then 2 else 0) + (if 4 ≤ pairs Q then 2 else 0) + (if 6 ≤ pairs Q then 2 else 0) ≤ pairs Q := by
    intro Q _
    obtain ⟨k, hk⟩ := even_pairs Q
    rw [hk]
    rcases le_or_gt k 0 with h0 | h0
    · have : k = 0 := by omega
      subst k; simp
    · rcases le_or_gt k 1 with h1 | h1
      · have : k = 1 := by omega
        subst k; simp
      · rcases le_or_gt k 2 with h2 | h2
        · have : k = 2 := by omega
          subst k; simp
        · split_ifs <;> omega
  have s := sum_le_sum term
  simp only [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at s
  dsimp only [pairs] at s
  simp only [mul_comm _ 2] at s
  omega

lemma tri_bound (X : Finset α) (c : Finset α → ℝ)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let P3 := X.powersetCard 3
    ((X ×ˢ P3).filter (fun x => x.1 ∈ x.2 ∧
      2 ≤ ((P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2)).card ∧
      ¬ ∃ w₁ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
        ∃ w₂ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
          w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card
    ≤ 16 * ((X.powersetCard 4).filter (fun Q =>
      6 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card := by
  dsimp only
  let P3 := X.powersetCard 3
  let Tset := (X ×ˢ P3).filter (fun x => x.1 ∈ x.2 ∧
    2 ≤ ((P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2)).card ∧
    ¬ ∃ w₁ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
      ∃ w₂ ∈ (P3.filter (x.1 ∈ ·)).filter (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2),
        w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)
  let D3 := (X.powersetCard 4).filter (fun Q =>
    6 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
  have subU : Tset ⊆ D3.biUnion (fun Q => Q ×ˢ Q.powersetCard 3) := by
    intro x hx
    obtain ⟨hxP, ax2, deg2, not_disj⟩ := mem_filter.mp hx
    obtain ⟨hxX, hx2P⟩ := mem_product.mp hxP
    obtain ⟨w₁, hw1, w₂, hw2, wne⟩ := one_lt_card.mp (by omega : 1 < ((P3.filter (x.1 ∈ ·)).filter
      (fun w => w ≠ x.2 ∧ c w = c x.2 ∧ (x.2 ∩ w).card = 2)).card)
    have wi2 : (w₁ ∩ w₂).card = 2 := by
      by_contra h
      exact not_disj ⟨w₁, hw1, w₂, hw2, wne, h⟩
    obtain ⟨hw1G, w1ne, w1c, w1i⟩ := mem_filter.mp hw1
    obtain ⟨hw2G, w2ne, w2c, w2i⟩ := mem_filter.mp hw2
    obtain ⟨hw1P, aw1⟩ := mem_filter.mp hw1G
    obtain ⟨hw2P, aw2⟩ := mem_filter.mp hw2G
    let Q := x.2 ∪ w₁
    have hx2_c : x.2.card = 3 := (mem_powersetCard.mp hx2P).2
    have hw1_c : w₁.card = 3 := (mem_powersetCard.mp hw1P).2
    have cQ : Q.card = 4 := by
      have cu := card_union_add_card_inter x.2 w₁
      dsimp [Q]; omega
    have QX : Q ⊆ X := union_subset (mem_powersetCard.mp hx2P).1 (mem_powersetCard.mp hw1P).1
    have inter_ne : ∀ S T : Finset α, S ∈ P3 → T ∈ P3 → x.1 ∈ S → x.1 ∈ T → (S ∩ T).card = 2 →
        (S.erase x.1 ∩ T.erase x.1).card = 1 := by
      intro S T _ _ aS aT hST
      have eq_er : S.erase x.1 ∩ T.erase x.1 = (S ∩ T).erase x.1 := by
        ext z; simp only [mem_inter, mem_erase]; tauto
      rw [eq_er, card_erase_of_mem (mem_inter.mpr ⟨aS, aT⟩), hST]
    have i_x2w2 := inter_ne x.2 w₂ hx2P hw2P ax2 aw2 w2i
    have i_w1w2 := inter_ne w₁ w₂ hw1P hw2P aw1 aw2 wi2
    obtain ⟨u, hu⟩ := card_eq_one.mp i_x2w2
    obtain ⟨v, hv⟩ := card_eq_one.mp i_w1w2
    have uv : u ≠ v := by
      intro e; subst e
      have ux2 : u ∈ x.2 := erase_subset _ _ (mem_inter.mp (hu ▸ mem_singleton_self u)).1
      have uw1 : u ∈ w₁ := erase_subset _ _ (mem_inter.mp (hv ▸ mem_singleton_self u)).1
      have uw2 : u ∈ w₂ := erase_subset _ _ (mem_inter.mp (hu ▸ mem_singleton_self u)).2
      have au : x.1 ≠ u := (mem_erase.mp (mem_inter.mp (hu ▸ mem_singleton_self u)).1).1.symm
      have uX : u ∈ X := (mem_powersetCard.mp hx2P).1 ux2
      have B2 : ({x.1, u} : Finset α).card = 2 := card_pair au
      have BX : ({x.1, u} : Finset α) ⊆ X := insert_subset hxX (singleton_subset_iff.mpr uX)
      have ef := edge_fiber X {x.1, u} c (c x.2) B2 (edges _ BX B2 (c x.2))
      have mem_f (T : Finset α) (hT : T ∈ P3) (aT : x.1 ∈ T) (uT : u ∈ T) (cT : c T = c x.2) :
          T ∈ ((X.powersetCard 3).filter ({x.1, u} ⊆ ·)).filter (fun S => c S = c x.2) := by
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨hT, ?_⟩, cT⟩
        intro z hz; rcases mem_insert.mp hz with rfl | hz
        · exact aT
        · rwa [mem_singleton.mp hz]
      have sub3 : ({x.2, w₁, w₂} : Finset (Finset α)) ⊆
          ((X.powersetCard 3).filter ({x.1, u} ⊆ ·)).filter (fun S => c S = c x.2) := by
        intro S hS; simp only [mem_insert, mem_singleton] at hS
        rcases hS with h | h | h <;> rw [h]
        · exact mem_f x.2 hx2P ax2 ux2 rfl
        · exact mem_f w₁ hw1P aw1 uw1 w1c
        · exact mem_f w₂ hw2P aw2 uw2 w2c
      have c3 := card_le_card sub3
      rw [card_eq_three.mpr ⟨x.2, w₁, w₂, w1ne.symm, w2ne.symm, wne, rfl⟩] at c3
      omega
    have e_w2 : (w₂.erase x.1).card = 2 := by rw [card_erase_of_mem aw2, (mem_powersetCard.mp hw2P).2]
    have w2subQ : w₂ ⊆ Q := by
      have eq_uv : ({u, v} : Finset α) = w₂.erase x.1 := by
        apply eq_of_subset_of_card_le
        · intro t ht; rcases mem_insert.mp ht with rfl | ht
          · exact (mem_inter.mp (hu ▸ mem_singleton_self _)).2
          · rw [mem_singleton.mp ht]; exact (mem_inter.mp (hv ▸ mem_singleton_self _)).2
        · rw [card_pair uv, e_w2]
      intro z hz
      by_cases za : z = x.1
      · subst za; exact mem_union_left _ ax2
      · have hz2 : z ∈ ({u, v} : Finset α) := eq_uv.symm ▸ mem_erase.mpr ⟨za, hz⟩
        rcases mem_insert.mp hz2 with rfl | h
        · exact mem_union_left _ (erase_subset _ _ (mem_inter.mp (hu ▸ mem_singleton_self _)).1)
        · rw [mem_singleton.mp h]
          exact mem_union_right _ (erase_subset _ _ (mem_inter.mp (hv ▸ mem_singleton_self _)).1)
    have x2m : x.2 ∈ Q.powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hx2P).2⟩
    have w1m : w₁ ∈ Q.powersetCard 3 := mem_powersetCard.mpr ⟨subset_union_right, (mem_powersetCard.mp hw1P).2⟩
    have w2m : w₂ ∈ Q.powersetCard 3 := mem_powersetCard.mpr ⟨w2subQ, (mem_powersetCard.mp hw2P).2⟩
    have sub6 : ({(x.2, w₁), (w₁, x.2), (x.2, w₂), (w₂, x.2), (w₁, w₂), (w₂, w₁)} :
        Finset (Finset α × Finset α)) ⊆
        (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun p => p.2 ≠ p.1 ∧ c p.2 = c p.1) := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨x2m, w1m⟩, w1ne, w1c⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w1m, x2m⟩, w1ne.symm, w1c.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨x2m, w2m⟩, w2ne, w2c⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w2m, x2m⟩, w2ne.symm, w2c.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w1m, w2m⟩, wne.symm, w2c.trans w1c.symm⟩
      · exact mem_filter.mpr ⟨mem_product.mpr ⟨w2m, w1m⟩, wne, w1c.trans w2c.symm⟩
    have c6 : ({(x.2, w₁), (w₁, x.2), (x.2, w₂), (w₂, x.2), (w₁, w₂), (w₂, w₁)} :
        Finset (Finset α × Finset α)).card = 6 := by
      have hn1 := w1ne; have hn2 := w1ne.symm; have hn3 := w2ne; have hn4 := w2ne.symm
      have hn5 := wne; have hn6 := wne.symm
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · intro k; exact hn5 (Prod.ext_iff.mp k).1
      all_goals simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]; tauto
    have qD3 : Q ∈ D3 := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨QX, cQ⟩, by rw [← c6]; exact card_le_card sub6⟩
    exact mem_biUnion.mpr ⟨Q, qD3, mem_product.mpr ⟨subset_union_left ax2, x2m⟩⟩
  refine (card_le_card subU).trans (card_biUnion_le.trans ?_)
  calc ∑ Q ∈ D3, (Q ×ˢ Q.powersetCard 3).card
      ≤ ∑ _Q ∈ D3, 16 := sum_le_sum fun Q hQ => by
          rw [card_product, card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hQ).1).2]
          decide
    _ = 16 * D3.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma sum_A_eq (X : Finset α) (c : Finset α → ℝ) :
    let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
    2 * ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card =
    ∑ a ∈ X, ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card := by
  dsimp only
  let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
  have step (a : α) : ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card =
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := by
    rw [card_filter_prod (X.powersetCard 3) (X.powersetCard 3)
      (fun g w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)]
    rw [← sum_filter_add_sum_filter_not (X.powersetCard 3) (a ∈ ·)]
    have z : ∑ g ∈ (X.powersetCard 3).filter (fun g => ¬ a ∈ g),
        ((X.powersetCard 3).filter (fun w => a ∈ g ∧ a ∈ w ∧ g ≠ w ∧ c g = c w ∧ (g ∩ w).card = 2)).card = 0 := by
      apply sum_eq_zero; intro g hg; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
      intro x _ h; exact (mem_filter.mp hg).2 h.1
    rw [z, add_zero]
    apply sum_congr rfl; intro g hg
    have ag : a ∈ g := (mem_filter.mp hg).2
    congr 1; ext w; simp only [Ga, mem_filter]
    exact ⟨fun h => ⟨h.1.1, ag, h.1.2, h.2.1.symm, h.2.2.1.symm, h.2.2.2⟩,
      fun h => ⟨⟨h.1, h.2.2.1⟩, h.2.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.2.2⟩⟩
  have step' : ∀ a, ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card =
      ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card := step
  rw [sum_congr rfl (fun a _ => step' a)]
  rw [exchange X (X.powersetCard 3 ×ˢ X.powersetCard 3)
    (fun a x => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)]
  rw [card_eq_sum_ones, mul_sum]
  rw [← sum_filter_add_sum_filter_not (X.powersetCard 3 ×ˢ X.powersetCard 3)
    (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)]
  have z2 : ∑ x ∈ (X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => ¬ (x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)),
      (X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2)).card = 0 := by
    apply sum_eq_zero; intro x hx; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
    intro a _ h; exact (mem_filter.mp hx).2 ⟨h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2⟩
  rw [z2, add_zero]
  apply sum_congr rfl
  intro x hx
  obtain ⟨hxP, xne, xcol, xi2⟩ := mem_filter.mp hx
  obtain ⟨hx1, _⟩ := mem_product.mp hxP
  have eqi : X.filter (fun a => a ∈ x.1 ∧ a ∈ x.2 ∧ x.1 ≠ x.2 ∧ c x.1 = c x.2 ∧ (x.1 ∩ x.2).card = 2) =
      x.1 ∩ x.2 := by
    ext a; simp only [mem_filter, mem_inter]
    exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩,
      fun h => ⟨(mem_powersetCard.mp hx1).1 h.1, h.1, h.2, xne.symm, xcol.symm, xi2⟩⟩
  rw [eqi, xi2, mul_one]

lemma sum_e_le (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2) :
    let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
    let A_ord := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    (∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1)) + 18 * (22644 - A_ord) ≤ 803862 := by
  dsimp only
  let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
  have A_ub := adj_upper X c hX edges
  have sumA_eq := sum_A_eq X c
  dsimp only at sumA_eq
  have per_v : ∀ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ≤
      17 * 630 + 9 * ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card := by
    intro a ha
    let R := (Ga a).image c
    have partG : Ga a = R.biUnion (fun r => (Ga a).filter (fun g => c g = r)) := by
      ext g; simp only [R, mem_biUnion, mem_image, mem_filter]
      exact ⟨fun hg => ⟨c g, ⟨g, hg, rfl⟩, hg, rfl⟩, fun ⟨_, _, hg, _⟩ => hg⟩
    have disjR : Set.PairwiseDisjoint (↑R : Set ℝ) (fun r => (Ga a).filter (fun g => c g = r)) := by
      intro r1 _ r2 _ hne; dsimp only [Function.onFun]; rw [disjoint_left]; intro g h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have lhs_split : ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) =
        ∑ r ∈ R, ((Ga a).filter (fun g => c g = r)).card *
          (((Ga a).filter (fun g => c g = r)).card - 1) := by
      nth_rw 1 [partG]
      rw [sum_biUnion disjR]
      apply sum_congr rfl
      intro r _
      have eq1 : ∀ g ∈ (Ga a).filter (fun g => c g = r),
          ((Ga a).filter (fun q => c q = c g)).card - 1 =
          ((Ga a).filter (fun q => c q = r)).card - 1 := by
        intro g hg; rw [(mem_filter.mp hg).2]
      rw [sum_congr rfl eq1, sum_const, smul_eq_mul]
    have rhs_split : ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card =
        ∑ r ∈ R, ∑ g ∈ (Ga a).filter (fun g => c g = r),
          (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
      nth_rw 1 [partG]
      rw [sum_biUnion disjR]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro g hg
      have cgr := (mem_filter.mp hg).2
      congr 1; ext w; simp only [mem_filter]; rw [cgr]; tauto
    have sum_e_v : ∑ r ∈ R, ((Ga a).filter (fun g => c g = r)).card = 630 := by
      have gvc : (Ga a).card = 630 := Gv_card X hX ha
      rw [← gvc]
      nth_rw 2 [partG]
      rw [card_biUnion disjR]
    have per_r : ∀ r ∈ R,
        ((Ga a).filter (fun g => c g = r)).card * (((Ga a).filter (fun g => c g = r)).card - 1) ≤
        17 * ((Ga a).filter (fun g => c g = r)).card +
        9 * ∑ g ∈ (Ga a).filter (fun g => c g = r),
          (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
      intro r _
      let L := (Ga a).filter (fun g => c g = r)
      have Le_36 : L.card ≤ 36 := by
        have fl := fan_le X c hX edges ha r
        refine le_trans (card_le_card_of_injOn (fun g => g.erase a) ?_ ?_) fl
        · intro g hg
          obtain ⟨hgG, cgr⟩ := mem_filter.mp hg
          obtain ⟨hg3, ag⟩ := mem_filter.mp hgG
          obtain ⟨gX, g3⟩ := mem_powersetCard.mp hg3
          refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · intro x hx; exact mem_erase.mpr ⟨(mem_erase.mp hx).1, gX (erase_subset _ _ hx)⟩
          · rw [card_erase_of_mem ag, g3]
          · rwa [insert_erase ag]
        · intro g1 hg1 g2 hg2 h
          dsimp only at h
          have ag1 := (mem_filter.mp (mem_filter.mp hg1).1).2
          have ag2 := (mem_filter.mp (mem_filter.mp hg2).1).2
          rw [← insert_erase ag1, h, insert_erase ag2]
      let dv (v : α) := (L.filter (fun g => v ∈ g)).card
      have exv : ∑ v ∈ X.erase a, dv v = 2 * L.card := by
        change (∑ v ∈ X.erase a, (L.filter (fun g => v ∈ g)).card) = 2 * L.card
        rw [exchange (X.erase a) L (fun v g => v ∈ g)]
        have eq2 : ∀ g ∈ L, ((X.erase a).filter (fun v => v ∈ g)).card = 2 := by
          intro g hg
          obtain ⟨hg3, ag⟩ := mem_filter.mp (mem_filter.mp hg).1
          obtain ⟨gX, g3⟩ := mem_powersetCard.mp hg3
          have s : (X.erase a).filter (fun v => v ∈ g) = g.erase a := by
            ext v; simp only [mem_filter, mem_erase]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, gX h.2⟩, h.2⟩⟩
          rw [s, card_erase_of_mem ag, g3]
        rw [sum_congr rfl eq2, sum_const, smul_eq_mul, mul_comm]
      have dv_pairs : ∑ v ∈ X.erase a, dv v * (dv v - 1) =
          ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
        have stepv (v : α) (_ : v ∈ X.erase a) : dv v * (dv v - 1) =
            ((L ×ˢ L).filter (fun p => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2)).card := by
          rw [card_filter_prod L L (fun g w => w ≠ g ∧ v ∈ g ∧ v ∈ w)]
          have : ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ v ∈ g ∧ v ∈ w)).card =
              ∑ g ∈ L.filter (fun g => v ∈ g), ((L.filter (fun w => v ∈ w)).erase g).card := by
            rw [← sum_filter_add_sum_filter_not L (fun g => v ∈ g)]
            have zz : ∑ g ∈ L.filter (fun g => ¬ v ∈ g), (L.filter (fun w => w ≠ g ∧ v ∈ g ∧ v ∈ w)).card = 0 := by
              apply sum_eq_zero; intro g hg; apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
              intro w _ h; exact (mem_filter.mp hg).2 h.2.1
            rw [zz, add_zero]
            apply sum_congr rfl; intro g hg
            congr 1; ext w; simp only [mem_filter, mem_erase]
            have vg := (mem_filter.mp hg).2
            tauto
          rw [this]
          have c1 : ∀ g ∈ L.filter (fun g => v ∈ g), ((L.filter (fun w => v ∈ w)).erase g).card = dv v - 1 := by
            intro g hg; exact card_erase_of_mem hg
          rw [sum_congr rfl c1, sum_const, smul_eq_mul]
        rw [sum_congr rfl (fun v hv => stepv v hv)]
        rw [exchange (X.erase a) (L ×ˢ L) (fun v p => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2)]
        have rhs_f : ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card =
            ((L ×ˢ L).filter (fun p => p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2)).card := by
          rw [card_filter_prod L L (fun g w => w ≠ g ∧ (g ∩ w).card = 2)]
        rw [rhs_f, card_eq_sum_ones ((L ×ˢ L).filter (fun p => p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2))]
        rw [← sum_filter_add_sum_filter_not (L ×ˢ L) (fun p => p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2)]
        have z0 : ∑ p ∈ (L ×ˢ L).filter (fun p => ¬ (p.2 ≠ p.1 ∧ (p.1 ∩ p.2).card = 2)),
            ((X.erase a).filter (fun v => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2)).card = 0 := by
          apply sum_eq_zero; intro p hp
          apply card_eq_zero.mpr; apply filter_eq_empty_iff.mpr
          intro v hv ⟨hne, vp1, vp2⟩
          obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_filter.mp hp).1
          have ax1 := (mem_filter.mp (mem_filter.mp hp1).1).2
          have ax2 := (mem_filter.mp (mem_filter.mp hp2).1).2
          have c1 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp1).1).1).2
          have c2 := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp2).1).1).2
          have av : a ≠ v := (mem_erase.mp hv).1.symm
          have sub2 : ({a, v} : Finset α) ⊆ p.1 ∩ p.2 := by
            intro z hz; rcases mem_insert.mp hz with rfl | hz
            · exact mem_inter.mpr ⟨ax1, ax2⟩
            · rw [mem_singleton.mp hz]; exact mem_inter.mpr ⟨vp1, vp2⟩
          have ge2 := card_le_card sub2
          rw [card_pair av] at ge2
          have lt3 : (p.1 ∩ p.2).card < 3 := by
            by_contra! k
            exact hne ((eq_of_subset_of_card_le inter_subset_right (by rw [c2]; exact k)).symm.trans
              (eq_of_subset_of_card_le inter_subset_left (by rw [c1]; exact k)))
          exact (mem_filter.mp hp).2 ⟨hne, by omega⟩
        rw [z0, add_zero]
        apply sum_congr rfl
        intro p hp
        obtain ⟨hpP, hne, hi2⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hpP
        have p1X := (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp hp1).1).1).1
        have ax1 := (mem_filter.mp (mem_filter.mp hp1).1).2
        have ax2 := (mem_filter.mp (mem_filter.mp hp2).1).2
        have eqe : (X.erase a).filter (fun v => p.2 ≠ p.1 ∧ v ∈ p.1 ∧ v ∈ p.2) = (p.1 ∩ p.2).erase a := by
          ext v; simp only [mem_filter, mem_erase, mem_inter]
          exact ⟨fun h => ⟨h.1.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨⟨h.1, p1X h.2.1⟩, hne, h.2.1, h.2.2⟩⟩
        rw [eqe, card_erase_of_mem (mem_inter.mpr ⟨ax1, ax2⟩), hi2]
      have four_e : 4 * L.card ≤ 72 + ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
        have step_v : ∀ v ∈ X.erase a, 2 * dv v ≤ 2 + dv v * (dv v - 1) := by
          intro v _
          rcases Nat.lt_trichotomy (dv v) 1 with h0 | h1 | h2
          · have : dv v = 0 := by omega
            rw [this]; decide
          · rw [h1]
          · have : 1 ≤ dv v := by omega
            zify [this]
            nlinarith
        have sv := sum_le_sum step_v
        rw [sum_add_distrib, ← mul_sum, exv, dv_pairs, sum_const, card_erase_of_mem ha, hX, smul_eq_mul] at sv
        omega
      by_cases le18 : L.card ≤ 18
      · refine le_trans ?_ (Nat.le_add_right _ _)
        calc L.card * (L.card - 1) ≤ L.card * 17 := Nat.mul_le_mul_left _ (by omega)
          _ = 17 * L.card := mul_comm _ _
      · have gt18 : 18 < L.card := by omega
        have h_int : (L.card : ℤ) * ((L.card : ℤ) - 1) ≤
            17 * (L.card : ℤ) + 9 * (4 * (L.card : ℤ) - 72) := by
          have hp : (0 : ℤ) ≤ ((L.card : ℤ) - 18) * (36 - (L.card : ℤ)) :=
            mul_nonneg (by omega) (by omega)
          nlinarith
        have h_cast : ((L.card * (L.card - 1) : ℕ) : ℤ) = (L.card : ℤ) * ((L.card : ℤ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        have h_four : 4 * (L.card : ℤ) - 72 ≤
            ((∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) := by
          omega
        have h_tot : ((L.card * (L.card - 1) : ℕ) : ℤ) ≤
            ((17 * L.card + 9 * ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) := by
          have h_rhs : ((17 * L.card + 9 * ∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) =
              17 * (L.card : ℤ) + 9 * ((∑ g ∈ L, (L.filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card : ℕ) : ℤ) := by
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
          rw [h_cast, h_rhs]; linarith only [h_int, h_four]
        exact Int.ofNat_le.mp h_tot
    rw [lhs_split, rhs_split]
    calc ∑ r ∈ R, ((Ga a).filter (fun g => c g = r)).card * (((Ga a).filter (fun g => c g = r)).card - 1)
        ≤ ∑ r ∈ R, (17 * ((Ga a).filter (fun g => c g = r)).card +
            9 * ∑ g ∈ (Ga a).filter (fun g => c g = r),
              (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card) :=
          sum_le_sum per_r
      _ = 17 * 630 + 9 * ∑ r ∈ R, ∑ g ∈ (Ga a).filter (fun g => c g = r),
            (((Ga a).filter (fun w => c w = r)).filter (fun w => w ≠ g ∧ (g ∩ w).card = 2)).card := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_e_v]
  have tot := sum_le_sum per_v
  dsimp only [Ga] at tot
  rw [sum_add_distrib, sum_const, hX, smul_eq_mul, ← mul_sum, ← sumA_eq] at tot
  omega

lemma count_master (X : Finset α) (c : Finset α → ℝ) (hX : X.card = 37)
    (edges : ∀ B ⊆ X, B.card = 2 → ∀ r, ((X \ B).filter fun z => c (insert z B) = r).card ≤ 2)
    (no_rb : ¬ ∃ Y ∈ X.powersetCard 5, ∀ p ∈ Y.powersetCard 3, ∀ q ∈ Y.powersetCard 3, p ≠ q → c p ≠ c q) :
    let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
    let A_ord := ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card
    let E1 := ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1)
    let EX := ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12)
    let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
    let D4 := ((X.powersetCard 4).filter (fun Q => 1 ≤ pairs Q)).card
    let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ pairs Q)).card
    let d3 := ((X.powersetCard 4).filter (fun Q => 6 ≤ pairs Q)).card
    let I := ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    279720 + 21 * (22644 - A_ord) + 50 * M + 34 * d3 ≤ E1 ∧
    301698 + 19 * (22644 - A_ord) + 50 * M + 18 * d3 ≤ E1 + 4 * I ∧
    23310 + 21 * (22644 - A_ord) ≤ EX ∧
    778554 ≤ 46 * D4 + E1 ∧
    E1 + 18 * (22644 - A_ord) ≤ 803862 ∧
    A_ord ≤ 22644 := by
  dsimp only
  let Ga (a : α) := (X.powersetCard 3).filter (a ∈ ·)
  let pairs (Q : Finset α) := ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card
  let D := (X.powersetCard 4).filter (fun Q => 1 ≤ pairs Q)
  let E := (X.powersetCard 5).filter (fun Y => ¬ ∃ d ∈ D, d ⊆ Y)
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have clean : ∀ Y ∈ E, ¬ ∃ d ∈ (X.powersetCard 4).filter
      (fun Q => ∃ s t : Finset α, s ∈ Q.powersetCard 3 ∧ t ∈ Q.powersetCard 3 ∧ s ≠ t ∧ c t = c s), d ⊆ Y := by
    intro Y hY ⟨d, hd, hdY⟩
    obtain ⟨hd4, s, t, hs, ht, hne, hcol⟩ := mem_filter.mp hd
    have h1 : (s, t) ∈ (d.powersetCard 3 ×ˢ d.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1) :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hs, ht⟩, hne.symm, hcol⟩
    exact (mem_filter.mp hY).2 ⟨d, mem_filter.mpr ⟨hd4, card_pos.mpr ⟨(s, t), h1⟩⟩, hdY⟩
  have has_pair : ∀ Y ∈ E, ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
      c p = c q ∧ (p ∩ q).card = 1 ∧ p ∪ q = Y := by
    intro Y hY
    obtain ⟨hY5, hno⟩ := mem_filter.mp hY
    obtain ⟨YX, Y5⟩ := mem_powersetCard.mp hY5
    have ex : ∃ p ∈ Y.powersetCard 3, ∃ q ∈ Y.powersetCard 3, p ≠ q ∧ c p = c q := by
      by_contra h
      exact no_rb ⟨Y, hY5, fun p hp q hq pq col => h ⟨p, hp, q, hq, pq, col⟩⟩
    obtain ⟨p, hp, q, hq, pq, col⟩ := ex
    obtain ⟨pY, p3⟩ := mem_powersetCard.mp hp
    obtain ⟨qY, q3⟩ := mem_powersetCard.mp hq
    have ule : (p ∪ q).card ≤ 5 := (card_le_card (union_subset pY qY)).trans Y5.le
    have cu := card_union_add_card_inter p q
    have lt3 : (p ∩ q).card < 3 := by
      by_contra! k
      have s1 := eq_of_subset_of_card_le inter_subset_left (by rw [p3]; exact k)
      have s2 := eq_of_subset_of_card_le inter_subset_right (by rw [q3]; exact k)
      exact pq (s1.symm.trans s2)
    have ne4 : (p ∪ q).card ≠ 4 := by
      intro h4
      have hin : (p, q) ∈ ((p ∪ q).powersetCard 3 ×ˢ (p ∪ q).powersetCard 3).filter
          (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_union_left, p3⟩,
          mem_powersetCard.mpr ⟨subset_union_right, q3⟩⟩, pq.symm, col.symm⟩
      exact hno ⟨p ∪ q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(union_subset pY qY).trans YX, h4⟩,
        card_pos.mpr ⟨(p, q), hin⟩⟩, union_subset pY qY⟩
    have u5 : (p ∪ q).card = 5 := by omega
    have un : p ∪ q = Y := eq_of_subset_of_card_le (union_subset pY qY) (by rw [u5, Y5])
    exact ⟨p, q, mem_powersetCard.mpr ⟨pY.trans YX, p3⟩, mem_powersetCard.mpr ⟨qY.trans YX, q3⟩,
      col, by omega, un⟩
  let p (Y : Finset α) : Finset α := if h : Y ∈ E then Classical.choose (has_pair Y h) else ∅
  let q (Y : Finset α) : Finset α := if h : Y ∈ E then Classical.choose (Classical.choose_spec (has_pair Y h)) else ∅
  have hpq : ∀ Y ∈ E, p Y ∈ X.powersetCard 3 ∧ q Y ∈ X.powersetCard 3 ∧
      c (p Y) = c (q Y) ∧ (p Y ∩ q Y).card = 1 ∧ p Y ∪ q Y = Y := by
    intro Y hY
    simp only [p, q, dif_pos hY]
    exact Classical.choose_spec (Classical.choose_spec (has_pair Y hY))
  let Ea (a : α) := E.filter (fun Y => a ∈ p Y ∩ q Y)
  have vb_all : ∀ a ∈ X,
      2 * (Ea a).card + ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ∧
      2 * (Ea a).card + 2 * ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) + 630 +
        ((Ga a).filter (fun g => 2 ≤ ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
          ¬ ∃ w₁ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
            ∃ w₂ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
              w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card ∧
      2 * (Ea a).card + 3 * ∑ g ∈ Ga a, ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ≤
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) + 1260 +
        2 * ((Ga a).filter (fun g => 2 ≤ ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
          ¬ ∃ w₁ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
            ∃ w₂ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
              w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card +
        4 * (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : α,
          Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
          c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card := by
    intro a ha
    refine vertex_bounds_both X c hX edges ha (Ea a) p q ?_ (fun Y hY => clean Y (mem_filter.mp hY).1)
    intro Y hY
    obtain ⟨hYE, aI⟩ := mem_filter.mp hY
    obtain ⟨p3, q3, col, i1, un⟩ := hpq Y hYE
    obtain ⟨b, hb⟩ := card_eq_one.mp i1
    rw [hb, mem_singleton] at aI
    rw [← aI] at hb
    exact ⟨p3, q3, col, hb, un⟩
  have sumE : ∑ a ∈ X, (Ea a).card = E.card := by
    change (∑ a ∈ X, (E.filter (fun Y => a ∈ p Y ∩ q Y)).card) = E.card
    rw [exchange X E (fun a Y => a ∈ p Y ∩ q Y), card_eq_sum_ones E]
    apply sum_congr rfl
    intro Y hY
    obtain ⟨p3, -, -, i1, -⟩ := hpq Y hY
    have : X.filter (fun a => a ∈ p Y ∩ q Y) = p Y ∩ q Y := by
      ext z; simp only [mem_filter]
      exact ⟨And.right, fun h => ⟨(mem_powersetCard.mp p3).1 (mem_inter.mp h).1, h⟩⟩
    rw [this, i1]
  have tot0 := sum_le_sum fun a ha => (vb_all a ha).1
  have tot1 := sum_le_sum fun a ha => (vb_all a ha).2.1
  have tot2 := sum_le_sum fun a ha => (vb_all a ha).2.2
  simp only [sum_add_distrib, ← mul_sum, sum_const, hX, smul_eq_mul, sumE] at tot0 tot1 tot2
  have sumA := sum_A_eq X c
  have sumN : ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ≤
      256410 + ∑ a ∈ X, ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12) := by
    have per (a : α) (ha : a ∈ X) :
        ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 1) ≤
        6930 + ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12) := by
      calc _ ≤ ∑ g ∈ Ga a, (11 + (((Ga a).filter (fun q => c q = c g)).card - 12)) :=
            sum_le_sum (fun g _ => by omega)
        _ = _ := by rw [sum_add_distrib, sum_const, Gv_card X hX ha, smul_eq_mul]
    calc _ ≤ ∑ a ∈ X, (6930 + ∑ g ∈ Ga a, (((Ga a).filter (fun q => c q = c g)).card - 12)) := sum_le_sum per
      _ = _ := by rw [sum_add_distrib, sum_const, hX, smul_eq_mul]
  have sumT : ∑ a ∈ X, ((Ga a).filter (fun g => 2 ≤ ((Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
      ¬ ∃ w₁ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
        ∃ w₂ ∈ (Ga a).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
          w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)).card ≤
      16 * ((X.powersetCard 4).filter (fun Q => 6 ≤ pairs Q)).card := by
    dsimp only [Ga]
    refine le_trans (le_of_eq ?_) (tri_bound X c edges)
    rw [card_filter_prod X (X.powersetCard 3)
      (fun a g => a ∈ g ∧ 2 ≤ (((X.powersetCard 3).filter (a ∈ ·)).filter
        (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2)).card ∧
        ¬ ∃ w₁ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
          ∃ w₂ ∈ ((X.powersetCard 3).filter (a ∈ ·)).filter (fun w => w ≠ g ∧ c w = c g ∧ (g ∩ w).card = 2),
            w₁ ≠ w₂ ∧ (w₁ ∩ w₂).card ≠ 2)]
    apply sum_congr rfl; intro a _; rw [filter_filter]
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d ∈ D, d ⊆ Y)
  rw [card_powersetCard, hX, show Nat.choose 37 5 = 435897 by decide] at parts
  have low := adj_lower4 X c
  have up := adj_upper X c hX edges
  have esum := sum_e_le X c hX edges
  dsimp only at sumA low up esum
  dsimp only [Ga, pairs, D, E] at *
  refine ⟨by omega, by omega, by omega, by omega, esum, up⟩

end OMA.R1H3R1H1R1.Count

namespace OMA.R1H3R1H1R1.Hyperbola
open Finset EuclideanGeometry Erdos827 OMA.R1H3R1H1R1.Geo
open scoped Classical

lemma cycC_to_parallelogram (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    {a : ℝ²} (ha : a ∈ X) {Q : Finset ℝ²} (hQ : Q ∈ (X.erase a).powersetCard 4)
    {r : ℝ} {b₁ b₂ b₃ b₄ : ℝ²} (hQeq : Q = {b₁, b₂, b₃, b₄})
    (c12 : c {a, b₁, b₂} = r) (c23 : c {a, b₂, b₃} = r)
    (c34 : c {a, b₃, b₄} = r) (c41 : c {a, b₄, b₁} = r) :
    4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card ∧
    b₁ + b₃ = b₂ + b₄ := by
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ
  have haQ : a ∉ Q := fun h => notMem_erase a X (QX h)
  have d := distinct4 (hQeq ▸ Q4)
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := d
  have QX' : Q ⊆ X := QX.trans (erase_subset a X)
  have h₁ : b₁ ∈ X := QX' (hQeq ▸ by simp)
  have h₂ : b₂ ∈ X := QX' (hQeq ▸ by simp)
  have h₃ : b₃ ∈ X := QX' (hQeq ▸ by simp)
  have h₄ : b₄ ∈ X := QX' (hQeq ▸ by simp)
  have a1 : a ≠ b₁ := fun e => haQ (hQeq ▸ by rw [e]; simp)
  have a2 : a ≠ b₂ := fun e => haQ (hQeq ▸ by rw [e]; simp)
  have a3 : a ≠ b₃ := fun e => haQ (hQeq ▸ by rw [e]; simp)
  have a4 : a ≠ b₄ := fun e => haQ (hQeq ▸ by rw [e]; simp)
  have oc (x y : ℝ²) (hx : x ∈ X) (hy : y ∈ X) (ax : a ≠ x) (ay : a ≠ y) (xy : x ≠ y)
      (hc : c {a, x, y} = r) : OnCircleOfRadius {a, x, y} r := by
    have s : ({a, x, y} : Finset ℝ²) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    exact (track _ s (card_eq_three.mpr ⟨a, x, y, ax, ay, xy, rfl⟩) r).mp hc
  have par := fan_parallelogram gp.2 ha h₁ h₂ h₃ h₄ a1 a2 a3 a4 ⟨d12, d13, d14, d23, d24, d34⟩
    (oc b₁ b₂ h₁ h₂ a1 a2 d12 c12) (oc b₂ b₃ h₂ h₃ a2 a3 d23 c23)
    (oc b₃ b₄ h₃ h₄ a3 a4 d34 c34) (oc b₄ b₁ h₄ h₁ a4 a1 d14.symm c41)
  have face (F : Finset ℝ²) (x y z : ℝ²) (hF : F = {x, y, z}) (xy : x ≠ y) (xz : x ≠ z)
      (yz : y ≠ z) (hx : x ∈ Q) (hy : y ∈ Q) (hz : z ∈ Q) :
      F ∈ Q.powersetCard 3 ∧ OnCircleOfRadius F (c F) := by
    have sub : F ⊆ Q := by
      rw [hF]; intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have c3 : F.card = 3 := by rw [hF]; exact card_eq_three.mpr ⟨x, y, z, xy, xz, yz, rfl⟩
    exact ⟨mem_powersetCard.mpr ⟨sub, c3⟩, (track F (sub.trans QX') c3 (c F)).mp rfl⟩
  let F1 : Finset ℝ² := {b₁, b₂, b₃}
  let F2 : Finset ℝ² := {b₂, b₃, b₄}
  let F3 : Finset ℝ² := {b₃, b₄, b₁}
  let F4 : Finset ℝ² := {b₄, b₁, b₂}
  obtain ⟨m1, o1⟩ := face F1 b₁ b₂ b₃ rfl d12 d13 d23 (hQeq ▸ by simp) (hQeq ▸ by simp) (hQeq ▸ by simp)
  obtain ⟨m2, o2⟩ := face F2 b₂ b₃ b₄ rfl d23 d24 d34 (hQeq ▸ by simp) (hQeq ▸ by simp) (hQeq ▸ by simp)
  obtain ⟨m3, -⟩ := face F3 b₃ b₄ b₁ rfl d34 d13.symm d14.symm (hQeq ▸ by simp) (hQeq ▸ by simp) (hQeq ▸ by simp)
  obtain ⟨m4, -⟩ := face F4 b₄ b₁ b₂ rfl d14.symm d24.symm d12 (hQeq ▸ by simp) (hQeq ▸ by simp) (hQeq ▸ by simp)
  have e2 : b₁ + b₃ - b₂ = b₄ := by rw [par]; abel
  have e4 : b₁ + b₃ - b₄ = b₂ := by rw [par]; abel
  have e1 : b₁ + b₃ - b₁ = b₃ := by abel
  have e3 : b₁ + b₃ - b₃ = b₁ := by abel
  have o3 : OnCircleOfRadius F3 (c F1) := by
    apply reflect_circle b₁ b₃ _ _ o1
    intro y hy; simp only [F3, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e3]; simp [F1]
    · rw [e4]; simp [F1]
    · rw [e1]; simp [F1]
  have o4 : OnCircleOfRadius F4 (c F2) := by
    apply reflect_circle b₁ b₃ _ _ o2
    intro y hy; simp only [F4, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · rw [e4]; simp [F2]
    · rw [e1]; simp [F2]
    · rw [e2]; simp [F2]
  have c3_1 : c F3 = c F1 := (track F3 ((mem_powersetCard.mp m3).1.trans QX') (mem_powersetCard.mp m3).2 (c F1)).mpr o3
  have c4_2 : c F4 = c F2 := (track F4 ((mem_powersetCard.mp m4).1.trans QX') (mem_powersetCard.mp m4).2 (c F2)).mpr o4
  have n12 : F1 ≠ F2 := fun e => by
    have : b₁ ∈ F2 := by rw [← e]; simp [F1]
    simp only [F2, mem_insert, mem_singleton] at this; tauto
  have n13 : F1 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e]; simp [F1]
    simp only [F3, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have n14 : F1 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e]; simp [F1]
    simp only [F4, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have n23 : F2 ≠ F3 := fun e => by
    have : b₂ ∈ F3 := by rw [← e]; simp [F2]
    simp only [F3, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have n24 : F2 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e]; simp [F2]
    simp only [F4, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have n34 : F3 ≠ F4 := fun e => by
    have : b₃ ∈ F4 := by rw [← e]; simp [F3]
    simp only [F4, mem_insert, mem_singleton] at this; rcases this with h | h | h <;> tauto
  have sub : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)) ⊆
      (Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m1, m3⟩, n13.symm, c3_1⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m3, m1⟩, n13, c3_1.symm⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m2, m4⟩, n24.symm, c4_2⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨m4, m2⟩, n24, c4_2.symm⟩
  have c4 : ({(F1, F3), (F3, F1), (F2, F4), (F4, F2)} : Finset (Finset ℝ² × Finset ℝ²)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · intro h; exact n24 (Prod.ext_iff.mp h).1
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n23 h.1.symm, fun h => n34 h.1⟩
    · simp only [mem_insert, mem_singleton, Prod.ext_iff, not_or]
      exact ⟨fun h => n13 h.1, fun h => n12 h.1, fun h => n14 h.1⟩
  exact ⟨c4 ▸ card_le_card sub, par⟩

lemma fan_cycle_to_M (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r) :
    let cyc (a : ℝ²) (Q : Finset ℝ²) := ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r
    let P_set := (X.powersetCard 4).filter (fun Q => ∃ a ∈ X \ Q, cyc a Q)
    let M_set := (X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
    P_set ⊆ M_set ∧
    (∀ Q ∈ P_set, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄) ∧
    (∑ a ∈ X, (((X.erase a).powersetCard 4).filter (cyc a)).card) =
      ∑ Q ∈ P_set, ((X \ Q).filter (fun a => cyc a Q)).card := by
  dsimp only
  let cyc (a : ℝ²) (Q : Finset ℝ²) := ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
    c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r
  let P_set := (X.powersetCard 4).filter (fun Q => ∃ a ∈ X \ Q, cyc a Q)
  let M_set := (X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
  have hsub : P_set ⊆ M_set ∧ ∀ Q ∈ P_set, ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄ := by
    have extract : ∀ Q ∈ P_set, ∃ b₁ b₂ b₃ b₄ : ℝ²,
        Q = {b₁, b₂, b₃, b₄} ∧
        4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card ∧
        b₁ + b₃ = b₂ + b₄ := by
      intro Q hQ
      obtain ⟨hQ4, a, haQ, r, b₁, b₂, b₃, b₄, hQeq, c12, c23, c34, c41⟩ := mem_filter.mp hQ
      obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
      obtain ⟨ha, anQ⟩ := mem_sdiff.mp haQ
      have hQe : Q ∈ (X.erase a).powersetCard 4 := mem_powersetCard.mpr ⟨subset_erase.mpr ⟨QX, anQ⟩, Q4⟩
      have hc := cycC_to_parallelogram X gp c track ha hQe hQeq c12 c23 c34 c41
      exact ⟨b₁, b₂, b₃, b₄, hQeq, hc.1, hc.2⟩
    constructor
    · intro Q hQ
      obtain ⟨b₁, b₂, b₃, b₄, _, h4, _⟩ := extract Q hQ
      exact mem_filter.mpr ⟨(mem_filter.mp hQ).1, h4⟩
    · intro Q hQ
      obtain ⟨b₁, b₂, b₃, b₄, hQeq, _, hpar⟩ := extract Q hQ
      exact ⟨b₁, b₂, b₃, b₄, hQeq, hpar⟩
  refine ⟨hsub.1, hsub.2, ?_⟩
  have stepL : ∀ a ∈ X, (((X.erase a).powersetCard 4).filter (cyc a)).card =
      (P_set.filter (fun Q => a ∉ Q ∧ cyc a Q)).card := by
    intro a ha
    congr 1; ext Q
    dsimp only [P_set]
    simp only [mem_filter]
    constructor
    · rintro ⟨hQe, hcyc⟩
      obtain ⟨Qe, Q4⟩ := mem_powersetCard.mp hQe
      have QX : Q ⊆ X := Qe.trans (erase_subset a X)
      have anQ : a ∉ Q := fun h => notMem_erase a X (Qe h)
      exact ⟨⟨mem_powersetCard.mpr ⟨QX, Q4⟩, a, mem_sdiff.mpr ⟨ha, anQ⟩, hcyc⟩, anQ, hcyc⟩
    · rintro ⟨hQP, anQ, hcyc⟩
      obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQP.1
      exact ⟨mem_powersetCard.mpr ⟨subset_erase.mpr ⟨QX, anQ⟩, Q4⟩, hcyc⟩
  rw [sum_congr rfl stepL, OMA.R1H3R1H1R1.Overlap.exchange X P_set (fun a Q => a ∉ Q ∧ cyc a Q)]
  apply sum_congr rfl; intro Q _
  congr 1; ext a; simp only [mem_filter, mem_sdiff]
  exact ⟨fun ⟨haX, hanQ, hcyc⟩ => ⟨⟨haX, hanQ⟩, hcyc⟩, fun ⟨⟨haX, hanQ⟩, hcyc⟩ => ⟨haX, hanQ, hcyc⟩⟩

private lemma cycC_poly_scalar (a0 a1 v0 v1 w0 w1 u0 u1 o10 o11 o20 o21 o30 o31 o40 o41 R2 : ℝ)
    (y10 : o10 = u0 - a0 / 2 + (v0 + w0) / 2)
    (y11 : o11 = u1 - a1 / 2 + (v1 + w1) / 2)
    (y40 : o40 = u0 - a0 / 2 - (v0 + w0) / 2)
    (y41 : o41 = u1 - a1 / 2 - (v1 + w1) / 2)
    (y20 : o20 = -u0 - a0 / 2 + (v0 - w0) / 2)
    (y21 : o21 = -u1 - a1 / 2 + (v1 - w1) / 2)
    (y30 : o30 = -u0 - a0 / 2 - (v0 - w0) / 2)
    (y31 : o31 = -u1 - a1 / 2 - (v1 - w1) / 2)
    (ho1 : o10 ^ 2 + o11 ^ 2 = R2)
    (ho2 : o20 ^ 2 + o21 ^ 2 = R2)
    (ho3 : o30 ^ 2 + o31 ^ 2 = R2)
    (ho4 : o40 ^ 2 + o41 ^ 2 = R2) :
    (w0 * w1 - v0 * v1) * (a0 ^ 2 - a1 ^ 2) +
      ((w1 ^ 2 - w0 ^ 2) - (v1 ^ 2 - v0 ^ 2)) * (a0 * a1) -
      (v0 * w1 - v1 * w0) * (v0 * w0 + v1 * w1) = 0 := by
  have h2ne0 : (2 : ℝ) ≠ 0 := by norm_num
  have eq14 : (u0 - a0 / 2) * (v0 + w0) + (u1 - a1 / 2) * (v1 + w1) = 0 := by
    have id14 : 2 * ((u0 - a0 / 2) * (v0 + w0) + (u1 - a1 / 2) * (v1 + w1)) =
        (o10 ^ 2 + o11 ^ 2) - (o40 ^ 2 + o41 ^ 2) := by
      rw [y10, y11, y40, y41]; ring
    have h_eq : (o10 ^ 2 + o11 ^ 2) - (o40 ^ 2 + o41 ^ 2) = 0 := by rw [ho1, ho4, sub_self]
    rw [h_eq] at id14
    exact (mul_eq_zero.mp id14).resolve_left h2ne0
  have eq23 : (u0 + a0 / 2) * (v0 - w0) + (u1 + a1 / 2) * (v1 - w1) = 0 := by
    have id23 : 2 * ((u0 + a0 / 2) * (v0 - w0) + (u1 + a1 / 2) * (v1 - w1)) =
        (o30 ^ 2 + o31 ^ 2) - (o20 ^ 2 + o21 ^ 2) := by
      rw [y20, y21, y30, y31]; ring
    have h_eq : (o30 ^ 2 + o31 ^ 2) - (o20 ^ 2 + o21 ^ 2) = 0 := by rw [ho3, ho2, sub_self]
    rw [h_eq] at id23
    exact (mul_eq_zero.mp id23).resolve_left h2ne0
  have eq12 : 2 * (u0 * a0 + u1 * a1) = v0 * w0 + v1 * w1 := by
    have id12 : 2 * (2 * (u0 * a0 + u1 * a1) - (v0 * w0 + v1 * w1)) =
        (o20 ^ 2 + o21 ^ 2 + o30 ^ 2 + o31 ^ 2) - (o10 ^ 2 + o11 ^ 2 + o40 ^ 2 + o41 ^ 2) := by
      rw [y10, y11, y40, y41, y20, y21, y30, y31]; ring
    have h_eq : (o20 ^ 2 + o21 ^ 2 + o30 ^ 2 + o31 ^ 2) - (o10 ^ 2 + o11 ^ 2 + o40 ^ 2 + o41 ^ 2) = 0 := by
      linear_combination ho2 + ho3 - ho1 - ho4
    rw [h_eq] at id12
    exact sub_eq_zero.mp ((mul_eq_zero.mp id12).resolve_left h2ne0)
  have eq_uv : 2 * (u0 * v0 + u1 * v1) = a0 * w0 + a1 * w1 := by linear_combination eq14 + eq23
  have eq_uw : 2 * (u0 * w0 + u1 * w1) = a0 * v0 + a1 * v1 := by linear_combination eq14 - eq23
  have eq_u0 : 2 * (v0 * w1 - v1 * w0) * u0 = w1 * (a0 * w0 + a1 * w1) - v1 * (a0 * v0 + a1 * v1) := by
    linear_combination w1 * eq_uv - v1 * eq_uw
  have eq_u1 : 2 * (v0 * w1 - v1 * w0) * u1 = -w0 * (a0 * w0 + a1 * w1) + v0 * (a0 * v0 + a1 * v1) := by
    linear_combination -w0 * eq_uv + v0 * eq_uw
  linear_combination -a0 * eq_u0 - a1 * eq_u1 + (v0 * w1 - v1 * w0) * eq12

private lemma cycC_hyperbola_symm (v0 v1 w0 w1 a0 a1 vu0 vu1 wu0 wu1 : ℝ)
    (h : (wu0 * wu1 - vu0 * vu1) * (a0 ^ 2 - a1 ^ 2) +
        ((wu1 ^ 2 - wu0 ^ 2) - (vu1 ^ 2 - vu0 ^ 2)) * (a0 * a1) -
        (vu0 * wu1 - vu1 * wu0) * (vu0 * wu0 + vu1 * wu1) = 0)
    (hc : (vu0 = v0 ∧ vu1 = v1 ∧ wu0 = w0 ∧ wu1 = w1) ∨
          (vu0 = v0 ∧ vu1 = v1 ∧ wu0 = -w0 ∧ wu1 = -w1) ∨
          (vu0 = -v0 ∧ vu1 = -v1 ∧ wu0 = w0 ∧ wu1 = w1) ∨
          (vu0 = -v0 ∧ vu1 = -v1 ∧ wu0 = -w0 ∧ wu1 = -w1) ∨
          (vu0 = w0 ∧ vu1 = w1 ∧ wu0 = v0 ∧ wu1 = v1) ∨
          (vu0 = w0 ∧ vu1 = w1 ∧ wu0 = -v0 ∧ wu1 = -v1) ∨
          (vu0 = -w0 ∧ vu1 = -w1 ∧ wu0 = v0 ∧ wu1 = v1) ∨
          (vu0 = -w0 ∧ vu1 = -w1 ∧ wu0 = -v0 ∧ wu1 = -v1)) :
    (w0 * w1 - v0 * v1) * (a0 ^ 2 - a1 ^ 2) +
        ((w1 ^ 2 - w0 ^ 2) - (v1 ^ 2 - v0 ^ 2)) * (a0 * a1) -
        (v0 * w1 - v1 * w0) * (v0 * w0 + v1 * w1) = 0 := by
  rcases hc with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact h
  · linear_combination h
  · linear_combination h
  · linear_combination h
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h
  · linear_combination -h

private lemma cycC_s_or_neg {Q : Finset ℝ²} {b₁ b₂ b₃ b₄ u₁ u₂ u₃ u₄ m : ℝ²}
    (hm : m = (1 / 2 : ℝ) • (b₁ + b₃))
    (hQeq : Q = {b₁, b₂, b₃, b₄}) (par : b₁ + b₃ = b₂ + b₄)
    (hQu : Q = {u₁, u₂, u₃, u₄}) (mu_eq : (1 / 2 : ℝ) • (u₁ + u₃) = m)
    (d13 : b₁ ≠ b₃) (d24 : b₂ ≠ b₄) (du12 : u₁ ≠ u₂) (du23 : u₂ ≠ u₃) :
    ((u₁ - m = b₁ - m ∧ u₂ - m = b₂ - m) ∨ (u₁ - m = b₁ - m ∧ u₂ - m = -(b₂ - m)) ∨
      (u₁ - m = -(b₁ - m) ∧ u₂ - m = b₂ - m) ∨ (u₁ - m = -(b₁ - m) ∧ u₂ - m = -(b₂ - m)) ∨
      (u₁ - m = b₂ - m ∧ u₂ - m = b₁ - m) ∨ (u₁ - m = b₂ - m ∧ u₂ - m = -(b₁ - m)) ∨
      (u₁ - m = -(b₂ - m) ∧ u₂ - m = b₁ - m) ∨ (u₁ - m = -(b₂ - m) ∧ u₂ - m = -(b₁ - m))) := by
  let v := b₁ - m
  let w := b₂ - m
  let vu := u₁ - m
  let wu := u₂ - m
  have b3_eq : b₃ - m = -v := by
    ext i; simp only [v, hm, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have b4_eq : b₄ - m = -w := by
    ext i; simp only [w, hm, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have := congrArg (fun z : ℝ² => z i) par; simp only [PiLp.add_apply] at this; linarith
  have mem_Q (u : ℝ²) (hu : u ∈ Q) : u - m = v ∨ u - m = -v ∨ u - m = w ∨ u - m = -w := by
    rw [hQeq] at hu; simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · left; rfl
    · right; right; left; rfl
    · right; left; exact b3_eq
    · right; right; right; exact b4_eq
  have vu_mem := mem_Q u₁ (hQu ▸ by simp)
  have wu_mem := mem_Q u₂ (hQu ▸ by simp)
  have hne1 : wu ≠ vu := fun e => du12 (by
    ext i; have := congrArg (fun z : ℝ² => z i) e
    simp only [vu, wu, PiLp.sub_apply] at this; linarith)
  have hne2 : wu ≠ -vu := by
    intro e
    have u3eq : u₃ - m = -vu := by
      ext i; have h0 := congrArg (fun z : ℝ² => z i) mu_eq
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, vu, PiLp.neg_apply, PiLp.sub_apply] at h0 ⊢
      linarith
    apply du23
    ext i; have := congrArg (fun z : ℝ² => z i) (e.trans u3eq.symm)
    simp only [wu, PiLp.sub_apply] at this; linarith
  have v_ne_neg : v ≠ -v := by
    intro e; apply d13; ext i
    have h0 := congrArg (fun z : ℝ² => z i) e
    have := congrArg (fun z : ℝ² => z i) b3_eq
    simp only [v, PiLp.neg_apply, PiLp.sub_apply] at h0 this; linarith
  have w_ne_neg : w ≠ -w := by
    intro e; apply d24; ext i
    have h0 := congrArg (fun z : ℝ² => z i) e
    have := congrArg (fun z : ℝ² => z i) b4_eq
    simp only [w, PiLp.neg_apply, PiLp.sub_apply] at h0 this; linarith
  rcases vu_mem with h | h | h | h <;> rcases wu_mem with k | k | k | k
  · exact absurd (k.trans h.symm) hne1
  · exact absurd (k.trans (congrArg Neg.neg h.symm)) hne2
  · exact Or.inl ⟨h, k⟩
  · exact Or.inr (Or.inl ⟨h, k⟩)
  · exact absurd (k.trans (by rw [show vu = -v from h, neg_neg])) hne2
  · exact absurd (k.trans h.symm) hne1
  · exact Or.inr (Or.inr (Or.inl ⟨h, k⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩)))))
  · exact absurd (k.trans h.symm) hne1
  · exact absurd (k.trans (congrArg Neg.neg h.symm)) hne2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h, k⟩))))))
  · exact absurd (k.trans (by rw [show vu = -w from h, neg_neg])) hne2
  · exact absurd (k.trans h.symm) hne1

lemma cycC_on_hyperbola (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    {a : ℝ²} (ha : a ∈ X) {Q : Finset ℝ²} (hQ4 : Q ∈ X.powersetCard 4) (anQ : a ∉ Q)
    {b₁ b₂ b₃ b₄ : ℝ²} (hQeq : Q = {b₁, b₂, b₃, b₄}) (par : b₁ + b₃ = b₂ + b₄)
    (hcyc : ∃ r : ℝ, ∃ u₁ u₂ u₃ u₄ : ℝ², Q = {u₁, u₂, u₃, u₄} ∧
      c {a, u₁, u₂} = r ∧ c {a, u₂, u₃} = r ∧ c {a, u₃, u₄} = r ∧ c {a, u₄, u₁} = r) :
    let m := (1 / 2 : ℝ) • (b₁ + b₃)
    let v := b₁ - m
    let w := b₂ - m
    let A := w 0 * w 1 - v 0 * v 1
    let B := (w 1 ^ 2 - w 0 ^ 2) - (v 1 ^ 2 - v 0 ^ 2)
    let C := (v 0 * w 1 - v 1 * w 0) * (v 0 * w 0 + v 1 * w 1)
    let x := a - m
    A * (x 0 ^ 2 - x 1 ^ 2) + B * (x 0 * x 1) - C = 0 ∧ 4 * A ^ 2 + B ^ 2 ≠ 0 := by
  dsimp only
  obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
  obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQeq ▸ Q4)
  have h₁ : b₁ ∈ X := QX (hQeq ▸ by simp)
  have h₂ : b₂ ∈ X := QX (hQeq ▸ by simp)
  have h₃ : b₃ ∈ X := QX (hQeq ▸ by simp)
  have h₄ : b₄ ∈ X := QX (hQeq ▸ by simp)
  let m := (1 / 2 : ℝ) • (b₁ + b₃)
  let v := b₁ - m
  let w := b₂ - m
  have hnz_AB : 4 * (w 0 * w 1 - v 0 * v 1) ^ 2 + ((w 1 ^ 2 - w 0 ^ 2) - (v 1 ^ 2 - v 0 ^ 2)) ^ 2 ≠ 0 := by
    have id_sq : 4 * (w 0 * w 1 - v 0 * v 1) ^ 2 + ((w 1 ^ 2 - w 0 ^ 2) - (v 1 ^ 2 - v 0 ^ 2)) ^ 2 =
        ((w 0 - v 0) ^ 2 + (w 1 - v 1) ^ 2) * ((w 0 + v 0) ^ 2 + (w 1 + v 1) ^ 2) := by ring
    rw [id_sq]
    apply mul_ne_zero
    · intro h
      have hwv0 : w 0 - v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 1 - v 1)])
      have hwv1 : w 1 - v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0 - v 0)])
      have h00 : b₁ 0 = b₂ 0 := by change b₂ 0 - m 0 - (b₁ 0 - m 0) = 0 at hwv0; linarith
      have h11 : b₁ 1 = b₂ 1 := by change b₂ 1 - m 1 - (b₁ 1 - m 1) = 0 at hwv1; linarith
      exact d12 (by ext i; fin_cases i; exact h00; exact h11)
    · intro h
      have hwv0 : w 0 + v 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 1 + v 1)])
      have hwv1 : w 1 + v 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (w 0 + v 0)])
      have b3eq : b₃ = m - v := by
        ext i; simp only [m, v, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
      have h30 := congrArg (fun z : ℝ² => z 0) b3eq
      have h31 := congrArg (fun z : ℝ² => z 1) b3eq
      simp only [PiLp.sub_apply] at h30 h31
      have h00 : b₂ 0 = b₃ 0 := by change b₂ 0 - m 0 + (b₁ 0 - m 0) = 0 at hwv0; change b₃ 0 = m 0 - (b₁ 0 - m 0) at h30; linarith
      have h11 : b₂ 1 = b₃ 1 := by change b₂ 1 - m 1 + (b₁ 1 - m 1) = 0 at hwv1; change b₃ 1 = m 1 - (b₁ 1 - m 1) at h31; linarith
      exact d23 (by ext i; fin_cases i; exact h00; exact h11)
  refine ⟨?_, hnz_AB⟩
  obtain ⟨r, u₁, u₂, u₃, u₄, hQu, c12, c23, c34, c41⟩ := hcyc
  have hQe : Q ∈ (X.erase a).powersetCard 4 := mem_powersetCard.mpr ⟨subset_erase.mpr ⟨QX, anQ⟩, Q4⟩
  have par_u := (cycC_to_parallelogram X gp c track ha hQe hQu c12 c23 c34 c41).2
  have du := distinct4 (hQu ▸ Q4)
  obtain ⟨du12, du13, du14, du23, du24, du34⟩ := du
  have hu1 : u₁ ∈ X := QX (hQu ▸ by simp)
  have hu2 : u₂ ∈ X := QX (hQu ▸ by simp)
  have hu3 : u₃ ∈ X := QX (hQu ▸ by simp)
  have hu4 : u₄ ∈ X := QX (hQu ▸ by simp)
  have au1 : a ≠ u₁ := fun e => anQ (hQu ▸ by rw [e]; simp)
  have au2 : a ≠ u₂ := fun e => anQ (hQu ▸ by rw [e]; simp)
  have au3 : a ≠ u₃ := fun e => anQ (hQu ▸ by rw [e]; simp)
  have au4 : a ≠ u₄ := fun e => anQ (hQu ▸ by rw [e]; simp)
  have ocu (x y : ℝ²) (hx : x ∈ X) (hy : y ∈ X) (ax : a ≠ x) (ay : a ≠ y) (xy : x ≠ y)
      (hc : c {a, x, y} = r) : OnCircleOfRadius {a, x, y} r := by
    have s : ({a, x, y} : Finset ℝ²) ⊆ X := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    exact (track _ s (card_eq_three.mpr ⟨a, x, y, ax, ay, xy, rfl⟩) r).mp hc
  obtain ⟨o₁, k₁⟩ := ocu u₁ u₂ hu1 hu2 au1 au2 du12 c12
  obtain ⟨o₃, k₃⟩ := ocu u₂ u₃ hu2 hu3 au2 au3 du23 c23
  obtain ⟨o₄, k₄⟩ := ocu u₃ u₄ hu3 hu4 au3 au4 du34 c34
  obtain ⟨o₂, k₂⟩ := ocu u₄ u₁ hu4 hu1 au4 au1 du14.symm c41
  have card4 (p q s t : ℝ²) (pq : p ≠ q) (ps : p ≠ s) (pt : p ≠ t) (qs : q ≠ s) (qt : q ≠ t)
      (st : s ≠ t) : ({p, q, s, t} : Finset ℝ²).card = 4 := by
    rw [card_insert_of_notMem (by simp [pq, ps, pt]), card_insert_of_notMem (by simp [qs, qt]), card_pair st]
  have n12 : o₁ ≠ o₂ := centres_ne (r := r) gp.2 ha hu2 hu1 hu4 (card4 _ _ _ _ au2 au1 au4 du12.symm du24 du14)
    (fun p hp => k₁ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => k₂ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have n13 : o₁ ≠ o₃ := centres_ne (r := r) gp.2 ha hu1 hu2 hu3 (card4 _ _ _ _ au1 au2 au3 du12 du13 du23)
    (fun p hp => k₁ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => k₃ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have n24 : o₂ ≠ o₄ := centres_ne (r := r) gp.2 ha hu1 hu4 hu3 (card4 _ _ _ _ au1 au4 au3 du14 du13 du34.symm)
    (fun p hp => k₂ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => k₄ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have n34 : o₃ ≠ o₄ := centres_ne (r := r) gp.2 ha hu2 hu3 hu4 (card4 _ _ _ _ au2 au3 au4 du23 du24 du34)
    (fun p hp => k₃ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
    (fun p hp => k₄ p (by simp only [mem_insert, mem_singleton] at hp ⊢; tauto))
  have ho12 := chord_sum au1 n12 (k₁ a (by simp)) (k₂ a (by simp)) (k₁ u₁ (by simp)) (k₂ u₁ (by simp))
  have ho13 := chord_sum au2 n13 (k₁ a (by simp)) (k₃ a (by simp)) (k₁ u₂ (by simp)) (k₃ u₂ (by simp))
  have ho24 := chord_sum au4 n24 (k₂ a (by simp)) (k₄ a (by simp)) (k₂ u₄ (by simp)) (k₄ u₄ (by simp))
  have ho34 := chord_sum au3 n34 (k₃ a (by simp)) (k₄ a (by simp)) (k₃ u₃ (by simp)) (k₄ u₃ (by simp))
  have mu_eq : (1 / 2 : ℝ) • (u₁ + u₃) = m := by
    have s4 : b₁ + b₂ + b₃ + b₄ = u₁ + u₂ + u₃ + u₄ := by
      have : ∑ p ∈ ({b₁, b₂, b₃, b₄} : Finset ℝ²), p = ∑ p ∈ ({u₁, u₂, u₃, u₄} : Finset ℝ²), p := by
        rw [← hQeq, ← hQu]
      rw [sum_insert (by simp [d12, d13, d14]), sum_insert (by simp [d23, d24]), sum_pair d34] at this
      rw [sum_insert (by simp [du12, du13, du14]), sum_insert (by simp [du23, du24]), sum_pair du34] at this
      abel_nf at this ⊢; exact this
    ext i
    have hpar := congrArg (fun z : ℝ² => z i) par
    have hparu := congrArg (fun z : ℝ² => z i) par_u
    have hs4 := congrArg (fun z : ℝ² => z i) s4
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m] at hpar hparu hs4 ⊢
    linarith
  let vu := u₁ - m
  let wu := u₂ - m
  let Au := wu 0 * wu 1 - vu 0 * vu 1
  let Bu := (wu 1 ^ 2 - wu 0 ^ 2) - (vu 1 ^ 2 - vu 0 ^ 2)
  let Cu := (vu 0 * wu 1 - vu 1 * wu 0) * (vu 0 * wu 0 + vu 1 * wu 1)
  have hu_poly : Au * ((a 0 - m 0) ^ 2 - (a 1 - m 1) ^ 2) + Bu * ((a 0 - m 0) * (a 1 - m 1)) - Cu = 0 := by
    let y₁ := o₁ - m - (1 / 2 : ℝ) • (a - m)
    let y₄ := o₄ - m - (1 / 2 : ℝ) • (a - m)
    let uu := (1 / 2 : ℝ) • (y₁ + y₄)
    have dsq : ∀ p o : ℝ², dist p o = r → (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = r ^ 2 := by
      intro p o h; rw [← dist_sq_two, h]
    have ha1 := dsq a o₁ (k₁ a (by simp))
    have ha2 := dsq a o₂ (k₂ a (by simp))
    have ha3 := dsq a o₃ (k₃ a (by simp))
    have ha4 := dsq a o₄ (k₄ a (by simp))
    have e12_0 := congrArg (fun z : ℝ² => z 0) ho12; have e12_1 := congrArg (fun z : ℝ² => z 1) ho12
    have e13_0 := congrArg (fun z : ℝ² => z 0) ho13; have e13_1 := congrArg (fun z : ℝ² => z 1) ho13
    have e24_0 := congrArg (fun z : ℝ² => z 0) ho24; have e24_1 := congrArg (fun z : ℝ² => z 1) ho24
    have e34_0 := congrArg (fun z : ℝ² => z 0) ho34; have e34_1 := congrArg (fun z : ℝ² => z 1) ho34
    have m0 := congrArg (fun z : ℝ² => z 0) mu_eq
    have m1 := congrArg (fun z : ℝ² => z 1) mu_eq
    have p0 := congrArg (fun z : ℝ² => z 0) par_u
    have p1 := congrArg (fun z : ℝ² => z 1) par_u
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e12_0 e12_1 e13_0 e13_1 e24_0 e24_1 e34_0 e34_1 m0 m1 p0 p1
    have y_coords :
        o₁ 0 - a 0 = uu 0 - (a 0 - m 0) / 2 + (vu 0 + wu 0) / 2 ∧
        o₁ 1 - a 1 = uu 1 - (a 1 - m 1) / 2 + (vu 1 + wu 1) / 2 ∧
        o₄ 0 - a 0 = uu 0 - (a 0 - m 0) / 2 - (vu 0 + wu 0) / 2 ∧
        o₄ 1 - a 1 = uu 1 - (a 1 - m 1) / 2 - (vu 1 + wu 1) / 2 ∧
        o₂ 0 - a 0 = -uu 0 - (a 0 - m 0) / 2 + (vu 0 - wu 0) / 2 ∧
        o₂ 1 - a 1 = -uu 1 - (a 1 - m 1) / 2 + (vu 1 - wu 1) / 2 ∧
        o₃ 0 - a 0 = -uu 0 - (a 0 - m 0) / 2 - (vu 0 - wu 0) / 2 ∧
        o₃ 1 - a 1 = -uu 1 - (a 1 - m 1) / 2 - (vu 1 - wu 1) / 2 := by
      simp only [uu, y₁, y₄, vu, wu, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    have ho1 : (o₁ 0 - a 0) ^ 2 + (o₁ 1 - a 1) ^ 2 = r ^ 2 := by rw [← ha1]; ring
    have ho2 : (o₂ 0 - a 0) ^ 2 + (o₂ 1 - a 1) ^ 2 = r ^ 2 := by rw [← ha2]; ring
    have ho3 : (o₃ 0 - a 0) ^ 2 + (o₃ 1 - a 1) ^ 2 = r ^ 2 := by rw [← ha3]; ring
    have ho4 : (o₄ 0 - a 0) ^ 2 + (o₄ 1 - a 1) ^ 2 = r ^ 2 := by rw [← ha4]; ring
    exact cycC_poly_scalar (a 0 - m 0) (a 1 - m 1) (vu 0) (vu 1) (wu 0) (wu 1) (uu 0) (uu 1)
      (o₁ 0 - a 0) (o₁ 1 - a 1) (o₂ 0 - a 0) (o₂ 1 - a 1) (o₃ 0 - a 0) (o₃ 1 - a 1) (o₄ 0 - a 0) (o₄ 1 - a 1) (r ^ 2)
      y_coords.1 y_coords.2.1 y_coords.2.2.1 y_coords.2.2.2.1
      y_coords.2.2.2.2.1 y_coords.2.2.2.2.2.1 y_coords.2.2.2.2.2.2.1 y_coords.2.2.2.2.2.2.2
      ho1 ho2 ho3 ho4
  have s_or_neg := cycC_s_or_neg (m := m) rfl hQeq par hQu mu_eq d13 d24 du12 du23
  have cpos (p q : ℝ²) (h : p = q) : p 0 = q 0 ∧ p 1 = q 1 :=
    ⟨congrArg (fun z : ℝ² => z 0) h, congrArg (fun z : ℝ² => z 1) h⟩
  have cneg (p q : ℝ²) (h : p = -q) : p 0 = -q 0 ∧ p 1 = -q 1 :=
    ⟨by simpa only [PiLp.neg_apply] using congrArg (fun z : ℝ² => z 0) h,
     by simpa only [PiLp.neg_apply] using congrArg (fun z : ℝ² => z 1) h⟩
  dsimp only [Au, Bu, Cu] at hu_poly
  refine cycC_hyperbola_symm (v 0) (v 1) (w 0) (w 1) (a 0 - m 0) (a 1 - m 1) (vu 0) (vu 1) (wu 0) (wu 1) hu_poly ?_
  rcases s_or_neg with ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩ | ⟨hv, hw⟩
  · exact Or.inl ⟨(cpos _ _ hv).1, (cpos _ _ hv).2, (cpos _ _ hw).1, (cpos _ _ hw).2⟩
  · exact Or.inr (Or.inl ⟨(cpos _ _ hv).1, (cpos _ _ hv).2, (cneg _ _ hw).1, (cneg _ _ hw).2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨(cneg _ _ hv).1, (cneg _ _ hv).2, (cpos _ _ hw).1, (cpos _ _ hw).2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨(cneg _ _ hv).1, (cneg _ _ hv).2, (cneg _ _ hw).1, (cneg _ _ hw).2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(cpos _ _ hv).1, (cpos _ _ hv).2, (cpos _ _ hw).1, (cpos _ _ hw).2⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(cpos _ _ hv).1, (cpos _ _ hv).2, (cneg _ _ hw).1, (cneg _ _ hw).2⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨(cneg _ _ hv).1, (cneg _ _ hv).2, (cpos _ _ hw).1, (cpos _ _ hw).2⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨(cneg _ _ hv).1, (cneg _ _ hv).2, (cneg _ _ hw).1, (cneg _ _ hw).2⟩))))))

private lemma qvf_poly_uv (p₁ p₂ p₃ m : ℝ²) (e0 e1 f0 f1 A B C u v : ℝ)
    (he0 : e0 = p₂ 0 - p₁ 0) (he1 : e1 = p₂ 1 - p₁ 1)
    (hf0 : f0 = p₃ 0 - p₁ 0) (hf1 : f1 = p₃ 1 - p₁ 1)
    (hp1 : A * ((p₁ 0 - m 0) ^ 2 - (p₁ 1 - m 1) ^ 2) + B * ((p₁ 0 - m 0) * (p₁ 1 - m 1)) - C = 0)
    (hp2 : A * ((p₂ 0 - m 0) ^ 2 - (p₂ 1 - m 1) ^ 2) + B * ((p₂ 0 - m 0) * (p₂ 1 - m 1)) - C = 0)
    (hp3 : A * ((p₃ 0 - m 0) ^ 2 - (p₃ 1 - m 1) ^ 2) + B * ((p₃ 0 - m 0) * (p₃ 1 - m 1)) - C = 0) :
    A * ((p₁ 0 + u * e0 + v * f0 - m 0) ^ 2 - (p₁ 1 + u * e1 + v * f1 - m 1) ^ 2) +
    B * ((p₁ 0 + u * e0 + v * f0 - m 0) * (p₁ 1 + u * e1 + v * f1 - m 1)) - C =
    (A * (e0 ^ 2 - e1 ^ 2) + B * (e0 * e1)) * (u * (u - 1)) +
    (2 * A * (e0 * f0 - e1 * f1) + B * (e0 * f1 + e1 * f0)) * (u * v) +
    (A * (f0 ^ 2 - f1 ^ 2) + B * (f0 * f1)) * (v * (v - 1)) := by
  have he0' : p₂ 0 = p₁ 0 + e0 := by linarith
  have he1' : p₂ 1 = p₁ 1 + e1 := by linarith
  have hf0' : p₃ 0 = p₁ 0 + f0 := by linarith
  have hf1' : p₃ 1 = p₁ 1 + f1 := by linarith
  rw [he0', he1'] at hp2; rw [hf0', hf1'] at hp3
  linear_combination (1 - u - v) * hp1 + u * hp2 + v * hp3

private lemma qvf_zero_imp_AB (p₁ p₂ p₃ m₁ m₂ : ℝ²)
    (e0 e1 f0 f1 Δ A₁ B₁ C₁ A₂ B₂ C₂ α₁ β₁ γ₁ α₂ β₂ γ₂ c₁ c₂ : ℝ)
    (he0 : e0 = p₂ 0 - p₁ 0) (he1 : e1 = p₂ 1 - p₁ 1)
    (hf0 : f0 = p₃ 0 - p₁ 0) (hf1 : f1 = p₃ 1 - p₁ 1)
    (hΔ_eq : Δ = e0 * f1 - e1 * f0) (hΔ : Δ ≠ 0)
    (hα1 : α₁ = A₁ * (e0 ^ 2 - e1 ^ 2) + B₁ * (e0 * e1))
    (hβ1 : β₁ = 2 * A₁ * (e0 * f0 - e1 * f1) + B₁ * (e0 * f1 + e1 * f0))
    (hγ1 : γ₁ = A₁ * (f0 ^ 2 - f1 ^ 2) + B₁ * (f0 * f1))
    (hα2 : α₂ = A₂ * (e0 ^ 2 - e1 ^ 2) + B₂ * (e0 * e1))
    (hβ2 : β₂ = 2 * A₂ * (e0 * f0 - e1 * f1) + B₂ * (e0 * f1 + e1 * f0))
    (hγ2 : γ₂ = A₂ * (f0 ^ 2 - f1 ^ 2) + B₂ * (f0 * f1))
    (hp11 : A₁ * ((p₁ 0 - m₁ 0) ^ 2 - (p₁ 1 - m₁ 1) ^ 2) + B₁ * ((p₁ 0 - m₁ 0) * (p₁ 1 - m₁ 1)) - C₁ = 0)
    (hp12 : A₁ * ((p₂ 0 - m₁ 0) ^ 2 - (p₂ 1 - m₁ 1) ^ 2) + B₁ * ((p₂ 0 - m₁ 0) * (p₂ 1 - m₁ 1)) - C₁ = 0)
    (hp13 : A₁ * ((p₃ 0 - m₁ 0) ^ 2 - (p₃ 1 - m₁ 1) ^ 2) + B₁ * ((p₃ 0 - m₁ 0) * (p₃ 1 - m₁ 1)) - C₁ = 0)
    (hp21 : A₂ * ((p₁ 0 - m₂ 0) ^ 2 - (p₁ 1 - m₂ 1) ^ 2) + B₂ * ((p₁ 0 - m₂ 0) * (p₁ 1 - m₂ 1)) - C₂ = 0)
    (hp22 : A₂ * ((p₂ 0 - m₂ 0) ^ 2 - (p₂ 1 - m₂ 1) ^ 2) + B₂ * ((p₂ 0 - m₂ 0) * (p₂ 1 - m₂ 1)) - C₂ = 0)
    (hp23 : A₂ * ((p₃ 0 - m₂ 0) ^ 2 - (p₃ 1 - m₂ 1) ^ 2) + B₂ * ((p₃ 0 - m₂ 0) * (p₃ 1 - m₂ 1)) - C₂ = 0)
    (hα : c₁ * α₁ + c₂ * α₂ = 0) (hβ : c₁ * β₁ + c₂ * β₂ = 0) (hγ : c₁ * γ₁ + c₂ * γ₂ = 0) :
    ∀ p : ℝ², c₁ * (A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁) +
      c₂ * (A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂) = 0 := by
  intro p
  let u := (f1 * (p 0 - p₁ 0) - f0 * (p 1 - p₁ 1)) / Δ
  let v := (-e1 * (p 0 - p₁ 0) + e0 * (p 1 - p₁ 1)) / Δ
  have px : p 0 = p₁ 0 + u * e0 + v * f0 := by dsimp [u, v]; field_simp [hΔ]; rw [hΔ_eq]; ring
  have py : p 1 = p₁ 1 + u * e1 + v * f1 := by dsimp [u, v]; field_simp [hΔ]; rw [hΔ_eq]; ring
  rw [px, py]
  rw [qvf_poly_uv p₁ p₂ p₃ m₁ e0 e1 f0 f1 A₁ B₁ C₁ u v he0 he1 hf0 hf1 hp11 hp12 hp13]
  rw [qvf_poly_uv p₁ p₂ p₃ m₂ e0 e1 f0 f1 A₂ B₂ C₂ u v he0 he1 hf0 hf1 hp21 hp22 hp23]
  rw [← hα1, ← hβ1, ← hγ1, ← hα2, ← hβ2, ← hγ2]
  linear_combination (u * (u - 1)) * hα + (u * v) * hβ + (v * (v - 1)) * hγ

private lemma qvf_coeff_zero (A₁ B₁ C₁ : ℝ) (m₁ : ℝ²) (A₂ B₂ C₂ : ℝ) (m₂ : ℝ²) (c₁ c₂ : ℝ)
    (h0 : ∀ p : ℝ², c₁ * (A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁) +
      c₂ * (A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂) = 0) :
    c₁ * A₁ + c₂ * A₂ = 0 ∧ c₁ * B₁ + c₂ * B₂ = 0 := by
  let mk (x y : ℝ) : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)
  have mk0 (x y : ℝ) : (mk x y) 0 = x := rfl
  have mk1 (x y : ℝ) : (mk x y) 1 = y := rfl
  have ev00 := h0 (mk 0 0)
  have ev10 := h0 (mk 1 0)
  have evm0 := h0 (mk (-1) 0)
  have ev01 := h0 (mk 0 1)
  have ev11 := h0 (mk 1 1)
  simp only [mk0, mk1] at ev00 ev10 evm0 ev01 ev11
  constructor <;> linarith

private lemma qvf_elim2 (u4 v4 u5 v5 α β : ℝ)
    (hu4 : u4 ≠ 0) (hu5 : u5 ≠ 0) (h245 : (u4 - 1) * v5 - (u5 - 1) * v4 ≠ 0)
    (e4 : 0 = α * (u4 * (u4 - 1)) + β * (u4 * v4))
    (e5 : 0 = α * (u5 * (u5 - 1)) + β * (u5 * v5)) : α = 0 ∧ β = 0 := by
  have d : (u4 * (u4 - 1)) * (u5 * v5) - (u5 * (u5 - 1)) * (u4 * v4) ≠ 0 := by
    have : (u4 * (u4 - 1)) * (u5 * v5) - (u5 * (u5 - 1)) * (u4 * v4) =
        u4 * u5 * ((u4 - 1) * v5 - (u5 - 1) * v4) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero hu4 hu5) h245
  have eqA : ((u4 * (u4 - 1)) * (u5 * v5) - (u5 * (u5 - 1)) * (u4 * v4)) * α = 0 := by
    linear_combination -(u5 * v5) * e4 + (u4 * v4) * e5
  have eqB : ((u4 * (u4 - 1)) * (u5 * v5) - (u5 * (u5 - 1)) * (u4 * v4)) * β = 0 := by
    linear_combination (u5 * (u5 - 1)) * e4 - (u4 * (u4 - 1)) * e5
  exact ⟨(mul_eq_zero.mp eqA).resolve_left d, (mul_eq_zero.mp eqB).resolve_left d⟩

lemma quad_vanish_five (X : Finset ℝ²) (gp : InGeneralPosition (X : Set ℝ²))
    (A₁ B₁ C₁ : ℝ) (m₁ : ℝ²) (nz₁ : 4 * A₁ ^ 2 + B₁ ^ 2 ≠ 0)
    (A₂ B₂ C₂ : ℝ) (m₂ : ℝ²) (nz₂ : 4 * A₂ ^ 2 + B₂ ^ 2 ≠ 0)
    (S : Finset ℝ²) (hSX : S ⊆ X) (hS5 : 5 ≤ S.card)
    (h1 : ∀ p ∈ S, A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁ = 0)
    (h2 : ∀ p ∈ S, A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂ = 0) :
    ∃ lam : ℝ, lam ≠ 0 ∧ ∀ p : ℝ²,
      A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂ =
      lam * (A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁) := by
  obtain ⟨S5, hS5sub, c5⟩ := exists_subset_card_eq hS5
  obtain ⟨p₁, S4, p1nS4, eqS5, c4⟩ := card_eq_succ.mp c5
  obtain ⟨p₂, S3, p2nS3, eqS4, c3⟩ := card_eq_succ.mp c4
  obtain ⟨p₃, S2, p3nS2, eqS3, c2⟩ := card_eq_succ.mp c3
  obtain ⟨p₄, S1, p4nS1, eqS2, c1⟩ := card_eq_succ.mp c2
  obtain ⟨p₅, hp5⟩ := card_eq_one.mp c1
  have sub_all : ∀ p, p ∈ ({p₁, p₂, p₃, p₄, p₅} : Finset ℝ²) → p ∈ S := by
    intro p hp
    apply hS5sub
    rw [← eqS5, ← eqS4, ← eqS3, ← eqS2, hp5]
    exact hp
  have mem1 := sub_all p₁ (by simp)
  have mem2 := sub_all p₂ (by simp)
  have mem3 := sub_all p₃ (by simp)
  have mem4 := sub_all p₄ (by simp)
  have mem5 := sub_all p₅ (by simp)
  have x1 := hSX mem1; have x2 := hSX mem2; have x3 := hSX mem3; have x4 := hSX mem4; have x5 := hSX mem5
  have n12 : p₁ ≠ p₂ := fun e => p1nS4 (by rw [← eqS4, e]; simp)
  have n13 : p₁ ≠ p₃ := fun e => p1nS4 (by rw [← eqS4, ← eqS3, e]; simp)
  have n14 : p₁ ≠ p₄ := fun e => p1nS4 (by rw [← eqS4, ← eqS3, ← eqS2, e]; simp)
  have n15 : p₁ ≠ p₅ := fun e => p1nS4 (by rw [← eqS4, ← eqS3, ← eqS2, hp5, e]; simp)
  have n23 : p₂ ≠ p₃ := fun e => p2nS3 (by rw [← eqS3, e]; simp)
  have n24 : p₂ ≠ p₄ := fun e => p2nS3 (by rw [← eqS3, ← eqS2, e]; simp)
  have n25 : p₂ ≠ p₅ := fun e => p2nS3 (by rw [← eqS3, ← eqS2, hp5, e]; simp)
  have n34 : p₃ ≠ p₄ := fun e => p3nS2 (by rw [← eqS2, e]; simp)
  have n35 : p₃ ≠ p₅ := fun e => p3nS2 (by rw [← eqS2, hp5, e]; simp)
  have n45 : p₄ ≠ p₅ := fun e => p4nS1 (by rw [hp5, e]; simp)
  let e0 := p₂ 0 - p₁ 0; let e1 := p₂ 1 - p₁ 1
  let f0 := p₃ 0 - p₁ 0; let f1 := p₃ 1 - p₁ 1
  let Δ := e0 * f1 - e1 * f0
  have hΔ : Δ ≠ 0 := det_ne_zero gp x1 x2 x3 n12 n13 n23
  let u4 := (f1 * (p₄ 0 - p₁ 0) - f0 * (p₄ 1 - p₁ 1)) / Δ
  let v4 := (-e1 * (p₄ 0 - p₁ 0) + e0 * (p₄ 1 - p₁ 1)) / Δ
  let u5 := (f1 * (p₅ 0 - p₁ 0) - f0 * (p₅ 1 - p₁ 1)) / Δ
  let v5 := (-e1 * (p₅ 0 - p₁ 0) + e0 * (p₅ 1 - p₁ 1)) / Δ
  have p4_rep : p₄ 0 = p₁ 0 + u4 * e0 + v4 * f0 ∧ p₄ 1 = p₁ 1 + u4 * e1 + v4 * f1 := by
    constructor <;> dsimp [u4, v4] <;> field_simp [hΔ] <;> ring
  have p5_rep : p₅ 0 = p₁ 0 + u5 * e0 + v5 * f0 ∧ p₅ 1 = p₁ 1 + u5 * e1 + v5 * f1 := by
    constructor <;> dsimp [u5, v5] <;> field_simp [hΔ] <;> ring
  have hu4 : u4 ≠ 0 := by
    intro h0
    have hd := det_ne_zero gp x1 x3 x4 n13 n14 n34
    apply hd
    have : f1 * (p₄ 0 - p₁ 0) - f0 * (p₄ 1 - p₁ 1) = 0 := (div_eq_zero_iff.mp h0).resolve_right hΔ
    linarith
  have hu5 : u5 ≠ 0 := by
    intro h0
    have hd := det_ne_zero gp x1 x3 x5 n13 n15 n35
    apply hd
    have : f1 * (p₅ 0 - p₁ 0) - f0 * (p₅ 1 - p₁ 1) = 0 := (div_eq_zero_iff.mp h0).resolve_right hΔ
    linarith
  have h245 : (u4 - 1) * v5 - (u5 - 1) * v4 ≠ 0 := by
    intro h0
    have hd := det_ne_zero gp x2 x4 x5 n24 n25 n45
    apply hd
    have hp40 : p₄ 0 - p₂ 0 = (u4 - 1) * e0 + v4 * f0 := by linarith [p4_rep.1]
    have hp41 : p₄ 1 - p₂ 1 = (u4 - 1) * e1 + v4 * f1 := by linarith [p4_rep.2]
    have hp50 : p₅ 0 - p₂ 0 = (u5 - 1) * e0 + v5 * f0 := by linarith [p5_rep.1]
    have hp51 : p₅ 1 - p₂ 1 = (u5 - 1) * e1 + v5 * f1 := by linarith [p5_rep.2]
    rw [hp40, hp41, hp50, hp51]
    linear_combination Δ * h0
  let α₁ := A₁ * (e0 ^ 2 - e1 ^ 2) + B₁ * (e0 * e1)
  let β₁ := 2 * A₁ * (e0 * f0 - e1 * f1) + B₁ * (e0 * f1 + e1 * f0)
  let γ₁ := A₁ * (f0 ^ 2 - f1 ^ 2) + B₁ * (f0 * f1)
  let α₂ := A₂ * (e0 ^ 2 - e1 ^ 2) + B₂ * (e0 * e1)
  let β₂ := 2 * A₂ * (e0 * f0 - e1 * f1) + B₂ * (e0 * f1 + e1 * f0)
  let γ₂ := A₂ * (f0 ^ 2 - f1 ^ 2) + B₂ * (f0 * f1)
  let zero_imp_AB (c₁ c₂ : ℝ) := qvf_zero_imp_AB p₁ p₂ p₃ m₁ m₂ e0 e1 f0 f1 Δ A₁ B₁ C₁ A₂ B₂ C₂
    α₁ β₁ γ₁ α₂ β₂ γ₂ c₁ c₂ rfl rfl rfl rfl rfl hΔ rfl rfl rfl rfl rfl rfl
    (h1 p₁ mem1) (h1 p₂ mem2) (h1 p₃ mem3) (h2 p₁ mem1) (h2 p₂ mem2) (h2 p₃ mem3)
  let coeff_zero (c₁ c₂ : ℝ) := qvf_coeff_zero A₁ B₁ C₁ m₁ A₂ B₂ C₂ m₂ c₁ c₂
  have h1_4 := qvf_poly_uv p₁ p₂ p₃ m₁ e0 e1 f0 f1 A₁ B₁ C₁ u4 v4 rfl rfl rfl rfl (h1 p₁ mem1) (h1 p₂ mem2) (h1 p₃ mem3)
  have h1_5 := qvf_poly_uv p₁ p₂ p₃ m₁ e0 e1 f0 f1 A₁ B₁ C₁ u5 v5 rfl rfl rfl rfl (h1 p₁ mem1) (h1 p₂ mem2) (h1 p₃ mem3)
  have h2_4 := qvf_poly_uv p₁ p₂ p₃ m₂ e0 e1 f0 f1 A₂ B₂ C₂ u4 v4 rfl rfl rfl rfl (h2 p₁ mem1) (h2 p₂ mem2) (h2 p₃ mem3)
  have h2_5 := qvf_poly_uv p₁ p₂ p₃ m₂ e0 e1 f0 f1 A₂ B₂ C₂ u5 v5 rfl rfl rfl rfl (h2 p₁ mem1) (h2 p₂ mem2) (h2 p₃ mem3)
  rw [← p4_rep.1, ← p4_rep.2, h1 p₄ mem4] at h1_4
  rw [← p5_rep.1, ← p5_rep.2, h1 p₅ mem5] at h1_5
  rw [← p4_rep.1, ← p4_rep.2, h2 p₄ mem4] at h2_4
  rw [← p5_rep.1, ← p5_rep.2, h2 p₅ mem5] at h2_5
  let elim2 (α β : ℝ) := qvf_elim2 u4 v4 u5 v5 α β hu4 hu5 h245
  have hγ1 : γ₁ ≠ 0 := by
    intro h0
    have h1_4' : 0 = α₁ * (u4 * (u4 - 1)) + β₁ * (u4 * v4) + γ₁ * (v4 * (v4 - 1)) := h1_4
    have h1_5' : 0 = α₁ * (u5 * (u5 - 1)) + β₁ * (u5 * v5) + γ₁ * (v5 * (v5 - 1)) := h1_5
    have e4 : 0 = α₁ * (u4 * (u4 - 1)) + β₁ * (u4 * v4) := by rw [h0, zero_mul, add_zero] at h1_4'; exact h1_4'
    have e5 : 0 = α₁ * (u5 * (u5 - 1)) + β₁ * (u5 * v5) := by rw [h0, zero_mul, add_zero] at h1_5'; exact h1_5'
    obtain ⟨a0, b0⟩ := elim2 α₁ β₁ e4 e5
    obtain ⟨A0, B0⟩ := coeff_zero 1 0 (zero_imp_AB 1 0
      (by rw [one_mul, zero_mul, add_zero, a0])
      (by rw [one_mul, zero_mul, add_zero, b0])
      (by rw [one_mul, zero_mul, add_zero, h0]))
    have hA1 : A₁ = 0 := by rw [one_mul, zero_mul, add_zero] at A0; exact A0
    have hB1 : B₁ = 0 := by rw [one_mul, zero_mul, add_zero] at B0; exact B0
    rw [hA1, hB1] at nz₁; norm_num at nz₁
  have hγ2 : γ₂ ≠ 0 := by
    intro h0
    have h2_4' : 0 = α₂ * (u4 * (u4 - 1)) + β₂ * (u4 * v4) + γ₂ * (v4 * (v4 - 1)) := h2_4
    have h2_5' : 0 = α₂ * (u5 * (u5 - 1)) + β₂ * (u5 * v5) + γ₂ * (v5 * (v5 - 1)) := h2_5
    have e4 : 0 = α₂ * (u4 * (u4 - 1)) + β₂ * (u4 * v4) := by rw [h0, zero_mul, add_zero] at h2_4'; exact h2_4'
    have e5 : 0 = α₂ * (u5 * (u5 - 1)) + β₂ * (u5 * v5) := by rw [h0, zero_mul, add_zero] at h2_5'; exact h2_5'
    obtain ⟨a0, b0⟩ := elim2 α₂ β₂ e4 e5
    obtain ⟨A0, B0⟩ := coeff_zero 0 1 (zero_imp_AB 0 1
      (by rw [zero_mul, one_mul, zero_add, a0])
      (by rw [zero_mul, one_mul, zero_add, b0])
      (by rw [zero_mul, one_mul, zero_add, h0]))
    have hA2 : A₂ = 0 := by rw [zero_mul, one_mul, zero_add] at A0; exact A0
    have hB2 : B₂ = 0 := by rw [zero_mul, one_mul, zero_add] at B0; exact B0
    rw [hA2, hB2] at nz₂; norm_num at nz₂
  have e4c : 0 = (-γ₂ * α₁ + γ₁ * α₂) * (u4 * (u4 - 1)) + (-γ₂ * β₁ + γ₁ * β₂) * (u4 * v4) := by
    linear_combination -γ₂ * h1_4 + γ₁ * h2_4
  have e5c : 0 = (-γ₂ * α₁ + γ₁ * α₂) * (u5 * (u5 - 1)) + (-γ₂ * β₁ + γ₁ * β₂) * (u5 * v5) := by
    linear_combination -γ₂ * h1_5 + γ₁ * h2_5
  obtain ⟨hαc, hβc⟩ := elim2 (-γ₂ * α₁ + γ₁ * α₂) (-γ₂ * β₁ + γ₁ * β₂) e4c e5c
  have hz := zero_imp_AB (-γ₂) γ₁ hαc hβc (by ring)
  refine ⟨γ₂ / γ₁, div_ne_zero hγ2 hγ1, fun p => ?_⟩
  have hp := hz p
  field_simp [hγ1]
  linear_combination hp

lemma proportional_same_midpoint
    (A₁ B₁ C₁ : ℝ) (m₁ : ℝ²)
    (A₂ B₂ C₂ : ℝ) (m₂ : ℝ²) (nz₂ : 4 * A₂ ^ 2 + B₂ ^ 2 ≠ 0)
    (lam : ℝ) (_hlam : lam ≠ 0)
    (heq : ∀ p : ℝ²,
      A₂ * ((p 0 - m₂ 0) ^ 2 - (p 1 - m₂ 1) ^ 2) + B₂ * ((p 0 - m₂ 0) * (p 1 - m₂ 1)) - C₂ =
      lam * (A₁ * ((p 0 - m₁ 0) ^ 2 - (p 1 - m₁ 1) ^ 2) + B₁ * ((p 0 - m₁ 0) * (p 1 - m₁ 1)) - C₁)) :
    m₂ = m₁ := by
  let mk (x y : ℝ) : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)
  have mk0 (x y : ℝ) : (mk x y) 0 = x := rfl
  have mk1 (x y : ℝ) : (mk x y) 1 = y := rfl
  have ev00 := heq (mk 0 0)
  have ev10 := heq (mk 1 0)
  have evm0 := heq (mk (-1) 0)
  have ev01 := heq (mk 0 1)
  have ev0m := heq (mk 0 (-1))
  have ev11 := heq (mk 1 1)
  simp only [mk0, mk1] at ev00 ev10 evm0 ev01 ev0m ev11
  have hA : A₂ = lam * A₁ := by linarith
  have hB : B₂ = lam * B₁ := by linarith
  have hL0 : -2 * A₂ * m₂ 0 - B₂ * m₂ 1 = lam * (-2 * A₁ * m₁ 0 - B₁ * m₁ 1) := by linarith
  have hL1 : 2 * A₂ * m₂ 1 - B₂ * m₂ 0 = lam * (2 * A₁ * m₁ 1 - B₁ * m₁ 0) := by linarith
  have d0 : 2 * A₂ * (m₂ 0 - m₁ 0) + B₂ * (m₂ 1 - m₁ 1) = 0 := by
    calc 2 * A₂ * (m₂ 0 - m₁ 0) + B₂ * (m₂ 1 - m₁ 1)
        = (2 * A₂ * m₂ 0 + B₂ * m₂ 1) - (2 * (lam * A₁) * m₁ 0 + (lam * B₁) * m₁ 1) := by rw [hA, hB]; ring
      _ = 0 := by linarith
  have d1 : B₂ * (m₂ 0 - m₁ 0) - 2 * A₂ * (m₂ 1 - m₁ 1) = 0 := by
    calc B₂ * (m₂ 0 - m₁ 0) - 2 * A₂ * (m₂ 1 - m₁ 1)
        = (B₂ * m₂ 0 - 2 * A₂ * m₂ 1) - ((lam * B₁) * m₁ 0 - 2 * (lam * A₁) * m₁ 1) := by rw [hA, hB]; ring
      _ = 0 := by linarith
  have k0 : (4 * A₂ ^ 2 + B₂ ^ 2) * (m₂ 0 - m₁ 0) = 0 := by linear_combination 2 * A₂ * d0 + B₂ * d1
  have k1 : (4 * A₂ ^ 2 + B₂ ^ 2) * (m₂ 1 - m₁ 1) = 0 := by linear_combination B₂ * d0 - 2 * A₂ * d1
  have h0' : m₂ 0 = m₁ 0 := sub_eq_zero.mp ((mul_eq_zero.mp k0).resolve_left nz₂)
  have h1' : m₂ 1 = m₁ 1 := sub_eq_zero.mp ((mul_eq_zero.mp k1).resolve_left nz₂)
  ext i; fin_cases i; exact h0'; exact h1'

lemma parallelograms_at_midpoint_le_153 (X : Finset ℝ²) (hX : X.card = 37) (m : ℝ²) :
    ((X.powersetCard 4).filter (fun Q =>
      ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄ ∧ (1 / 2 : ℝ) • (b₁ + b₃) = m)).card ≤ 153 := by
  let S := (X.powersetCard 2).filter (fun e => ∃ x y : ℝ², e = {x, y} ∧ x + y = (2 : ℝ) • m)
  have S_disj : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    intro e₁ he1 e₂ he2 hne
    rw [disjoint_left]
    intro z hz1 hz2
    have sym_eq : ∀ e : Finset ℝ², e ∈ S → z ∈ e → e = {z, (2 : ℝ) • m - z} := by
      intro e he hz
      obtain ⟨_, x, y, eq, s⟩ := mem_filter.mp he
      rw [eq] at hz ⊢
      rcases mem_insert.mp hz with hx | hz
      · have : (2 : ℝ) • m - x = y := by rw [← s]; abel
        rw [hx, this]
      · have hy := mem_singleton.mp hz
        have : (2 : ℝ) • m - y = x := by rw [← s]; abel
        rw [hy, this, pair_comm]
    exact hne ((sym_eq e₁ he1 hz1).trans (sym_eq e₂ he2 hz2).symm)
  have Sle18 : S.card ≤ 18 := by
    have subU : S.biUnion id ⊆ X := biUnion_subset.mpr fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).1
    have cardU := card_le_card subU
    have hdisj : Set.PairwiseDisjoint (↑S : Set (Finset ℝ²)) id := fun e₁ he1 e₂ he2 hne => S_disj e₁ he1 e₂ he2 hne
    rw [card_biUnion hdisj] at cardU
    have eq2 : ∀ e ∈ S, (id e).card = 2 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
    rw [sum_congr rfl eq2, sum_const, smul_eq_mul, hX] at cardU
    omega
  have inj : ((X.powersetCard 4).filter (fun Q =>
      ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄ ∧ (1 / 2 : ℝ) • (b₁ + b₃) = m)).card ≤
      (S.powersetCard 2).card := by
    apply card_le_card_of_injOn (fun Q => S.filter (· ⊆ Q))
    · intro Q hQ
      obtain ⟨hQ4, b₁, b₂, b₃, b₄, hQeq, par, hm⟩ := mem_filter.mp hQ
      obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
      obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQeq ▸ Q4)
      have sum2_13 : b₁ + b₃ = (2 : ℝ) • m := by rw [← hm]; module
      have sum2_24 : b₂ + b₄ = (2 : ℝ) • m := by rw [← par, sum2_13]
      let e1 : Finset ℝ² := {b₁, b₃}
      let e2 : Finset ℝ² := {b₂, b₄}
      have e1S : e1 ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
        apply QX; rw [hQeq]; simp only [e1, mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d13⟩,
        b₁, b₃, rfl, sum2_13⟩
      have e2S : e2 ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
        apply QX; rw [hQeq]; simp only [e2, mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d24⟩,
        b₂, b₄, rfl, sum2_24⟩
      have ene : e1 ≠ e2 := fun k => by
        have : b₁ ∈ e2 := by rw [← k]; simp [e1]
        simp only [e2, mem_insert, mem_singleton] at this; rcases this with h | h <;> tauto
      have h_eq : S.filter (· ⊆ Q) = {e1, e2} := by
        ext e; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨heS, heQ⟩
          have he2 := (mem_powersetCard.mp (mem_filter.mp heS).1).2
          by_cases h1 : Disjoint e e1
          · right
            apply eq_of_subset_of_card_le
            · intro z hz
              have zQ := heQ hz
              rw [hQeq] at zQ; simp only [mem_insert, mem_singleton] at zQ
              rcases zQ with hz1 | hz2 | hz3 | hz4
              · exact absurd (mem_inter.mpr ⟨hz1 ▸ hz, by simp [e1]⟩) (disjoint_iff_inter_eq_empty.mp h1 ▸ notMem_empty _)
              · rw [hz2]; simp [e2]
              · exact absurd (mem_inter.mpr ⟨hz3 ▸ hz, by simp [e1]⟩) (disjoint_iff_inter_eq_empty.mp h1 ▸ notMem_empty _)
              · rw [hz4]; simp [e2]
            · rw [card_pair d24, he2]
          · left
            by_contra hne
            exact absurd (S_disj e heS e1 e1S hne) h1
        · rintro (rfl | rfl)
          · refine ⟨e1S, fun z hz => ?_⟩; rw [hQeq]; simp only [e1, mem_insert, mem_singleton] at hz ⊢; tauto
          · refine ⟨e2S, fun z hz => ?_⟩; rw [hQeq]; simp only [e2, mem_insert, mem_singleton] at hz ⊢; tauto
      dsimp only
      rw [h_eq]
      exact mem_powersetCard.mpr ⟨fun e he => by
        rcases mem_insert.mp he with rfl | he
        · exact e1S
        · rw [mem_singleton.mp he]; exact e2S, card_pair ene⟩
    · intro Q1 hQ1 Q2 hQ2 heq
      obtain ⟨hQ1_4, b₁, b₂, b₃, b₄, hQ1eq, par1, hm1⟩ := mem_filter.mp hQ1
      obtain ⟨hQ2_4, c₁, c₂, c₃, c₄, hQ2eq, par2, hm2⟩ := mem_filter.mp hQ2
      have Q1_sub : Q1 ⊆ (S.filter (· ⊆ Q1)).biUnion id := by
        obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQ1eq ▸ (mem_powersetCard.mp hQ1_4).2)
        have s13 : b₁ + b₃ = (2 : ℝ) • m := by rw [← hm1]; module
        have s24 : b₂ + b₄ = (2 : ℝ) • m := by rw [← par1, s13]
        have e1S : ({b₁, b₃} : Finset ℝ²) ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
          apply (mem_powersetCard.mp hQ1_4).1; rw [hQ1eq]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d13⟩,
          b₁, b₃, rfl, s13⟩
        have e2S : ({b₂, b₄} : Finset ℝ²) ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
          apply (mem_powersetCard.mp hQ1_4).1; rw [hQ1eq]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d24⟩,
          b₂, b₄, rfl, s24⟩
        have sub13 : ({b₁, b₃} : Finset ℝ²) ⊆ Q1 := fun t ht => by
          rw [hQ1eq]; simp only [mem_insert, mem_singleton] at ht ⊢; tauto
        have sub24 : ({b₂, b₄} : Finset ℝ²) ⊆ Q1 := fun t ht => by
          rw [hQ1eq]; simp only [mem_insert, mem_singleton] at ht ⊢; tauto
        intro z hz; rw [hQ1eq] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with hz1 | hz2 | hz3 | hz4
        · rw [hz1]; exact mem_biUnion.mpr ⟨{b₁, b₃}, mem_filter.mpr ⟨e1S, sub13⟩, by simp⟩
        · rw [hz2]; exact mem_biUnion.mpr ⟨{b₂, b₄}, mem_filter.mpr ⟨e2S, sub24⟩, by simp⟩
        · rw [hz3]; exact mem_biUnion.mpr ⟨{b₁, b₃}, mem_filter.mpr ⟨e1S, sub13⟩, by simp⟩
        · rw [hz4]; exact mem_biUnion.mpr ⟨{b₂, b₄}, mem_filter.mpr ⟨e2S, sub24⟩, by simp⟩
      have Q2_sub : Q2 ⊆ (S.filter (· ⊆ Q2)).biUnion id := by
        obtain ⟨d12, d13, d14, d23, d24, d34⟩ := distinct4 (hQ2eq ▸ (mem_powersetCard.mp hQ2_4).2)
        have s13 : c₁ + c₃ = (2 : ℝ) • m := by rw [← hm2]; module
        have s24 : c₂ + c₄ = (2 : ℝ) • m := by rw [← par2, s13]
        have e1S : ({c₁, c₃} : Finset ℝ²) ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
          apply (mem_powersetCard.mp hQ2_4).1; rw [hQ2eq]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d13⟩,
          c₁, c₃, rfl, s13⟩
        have e2S : ({c₂, c₄} : Finset ℝ²) ∈ S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun z hz => by
          apply (mem_powersetCard.mp hQ2_4).1; rw [hQ2eq]; simp only [mem_insert, mem_singleton] at hz ⊢; tauto, card_pair d24⟩,
          c₂, c₄, rfl, s24⟩
        have sub13 : ({c₁, c₃} : Finset ℝ²) ⊆ Q2 := fun t ht => by
          rw [hQ2eq]; simp only [mem_insert, mem_singleton] at ht ⊢; tauto
        have sub24 : ({c₂, c₄} : Finset ℝ²) ⊆ Q2 := fun t ht => by
          rw [hQ2eq]; simp only [mem_insert, mem_singleton] at ht ⊢; tauto
        intro z hz; rw [hQ2eq] at hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with hz1 | hz2 | hz3 | hz4
        · rw [hz1]; exact mem_biUnion.mpr ⟨{c₁, c₃}, mem_filter.mpr ⟨e1S, sub13⟩, by simp⟩
        · rw [hz2]; exact mem_biUnion.mpr ⟨{c₂, c₄}, mem_filter.mpr ⟨e2S, sub24⟩, by simp⟩
        · rw [hz3]; exact mem_biUnion.mpr ⟨{c₁, c₃}, mem_filter.mpr ⟨e1S, sub13⟩, by simp⟩
        · rw [hz4]; exact mem_biUnion.mpr ⟨{c₂, c₄}, mem_filter.mpr ⟨e2S, sub24⟩, by simp⟩
      have b1 : (S.filter (· ⊆ Q1)).biUnion id ⊆ Q1 := biUnion_subset.mpr fun e he => (mem_filter.mp he).2
      have b2 : (S.filter (· ⊆ Q2)).biUnion id ⊆ Q2 := biUnion_subset.mpr fun e he => (mem_filter.mp he).2
      have eqU1 : Q1 = (S.filter (· ⊆ Q1)).biUnion id := Subset.antisymm Q1_sub b1
      have eqU2 : Q2 = (S.filter (· ⊆ Q2)).biUnion id := Subset.antisymm Q2_sub b2
      dsimp only at heq
      rw [eqU1, eqU2, heq]
  refine inj.trans ?_
  rw [card_powersetCard]
  exact Nat.choose_le_choose 2 Sle18 |>.trans (by decide)

lemma fan_hyperbola_bound (X : Finset ℝ²) (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    (c : Finset ℝ² → ℝ) (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r) :
    let M := ((X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card
    let I := ∑ a ∈ X, (((X.erase a).powersetCard 4).filter (fun Q => ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
      Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
      c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r)).card
    I ≤ 31 * M ∨ I ≤ 33 * min M 153 + 9 * (M - min M 153) := by
  dsimp only
  let cyc (a : ℝ²) (Q : Finset ℝ²) := ∃ r : ℝ, ∃ b₁ b₂ b₃ b₄ : ℝ²,
    Q = {b₁, b₂, b₃, b₄} ∧ c {a, b₁, b₂} = r ∧ c {a, b₂, b₃} = r ∧
    c {a, b₃, b₄} = r ∧ c {a, b₄, b₁} = r
  let P_set := (X.powersetCard 4).filter (fun Q => ∃ a ∈ X \ Q, cyc a Q)
  let M_set := (X.powersetCard 4).filter (fun Q => 4 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)
  obtain ⟨hPM, hpar, hIeq⟩ := fan_cycle_to_M X gp c track
  have P_le_M : P_set.card ≤ M_set.card := card_le_card hPM
  let fib (Q : Finset ℝ²) := (X \ Q).filter (fun a => cyc a Q)
  have deg_le33 : ∀ Q ∈ P_set, (fib Q).card ≤ 33 := by
    intro Q hQ
    have hQ4 := (mem_filter.mp hQ).1
    obtain ⟨QX, Q4⟩ := mem_powersetCard.mp hQ4
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [card_sdiff_of_subset QX, hX, Q4]
  by_cases hbig : ∃ Q₀ ∈ P_set, 32 ≤ (fib Q₀).card
  · right
    obtain ⟨Q₀, hQ0, h32⟩ := hbig
    have b0 := Classical.choose (hpar Q₀ hQ0)
    have ex_par (Q : Finset ℝ²) (hQ : Q ∈ P_set) :
        ∃ b₁ b₂ b₃ b₄ : ℝ², Q = {b₁, b₂, b₃, b₄} ∧ b₁ + b₃ = b₂ + b₄ := hpar Q hQ
    let b1 (Q : Finset ℝ²) := if h : Q ∈ P_set then Classical.choose (ex_par Q h) else 0
    let b2 (Q : Finset ℝ²) := if h : Q ∈ P_set then Classical.choose (Classical.choose_spec (ex_par Q h)) else 0
    let b3 (Q : Finset ℝ²) := if h : Q ∈ P_set then Classical.choose (Classical.choose_spec (Classical.choose_spec (ex_par Q h))) else 0
    let b4 (Q : Finset ℝ²) := if h : Q ∈ P_set then Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ex_par Q h)))) else 0
    have hpars (Q : Finset ℝ²) (hQ : Q ∈ P_set) :
        Q = {b1 Q, b2 Q, b3 Q, b4 Q} ∧ b1 Q + b3 Q = b2 Q + b4 Q := by
      simp only [b1, b2, b3, b4, dif_pos hQ]
      exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (ex_par Q hQ))))
    let mQ (Q : Finset ℝ²) := (1 / 2 : ℝ) • (b1 Q + b3 Q)
    let vQ (Q : Finset ℝ²) := b1 Q - mQ Q
    let wQ (Q : Finset ℝ²) := b2 Q - mQ Q
    let AQ (Q : Finset ℝ²) := wQ Q 0 * wQ Q 1 - vQ Q 0 * vQ Q 1
    let BQ (Q : Finset ℝ²) := (wQ Q 1 ^ 2 - wQ Q 0 ^ 2) - (vQ Q 1 ^ 2 - vQ Q 0 ^ 2)
    let CQ (Q : Finset ℝ²) := (vQ Q 0 * wQ Q 1 - vQ Q 1 * wQ Q 0) * (vQ Q 0 * wQ Q 0 + vQ Q 1 * wQ Q 1)
    let PQ (Q : Finset ℝ²) (p : ℝ²) := AQ Q * ((p 0 - mQ Q 0) ^ 2 - (p 1 - mQ Q 1) ^ 2) +
      BQ Q * ((p 0 - mQ Q 0) * (p 1 - mQ Q 1)) - CQ Q
    have prop_on (Q : Finset ℝ²) (hQ : Q ∈ P_set) :
        (∀ a ∈ fib Q, PQ Q a = 0) ∧ 4 * AQ Q ^ 2 + BQ Q ^ 2 ≠ 0 := by
      have hQ4 := (mem_filter.mp hQ).1
      obtain ⟨_, a0, ha0Q, hcyc0⟩ := mem_filter.mp hQ
      obtain ⟨ha0, anQ0⟩ := mem_sdiff.mp ha0Q
      have hyp0 := cycC_on_hyperbola X gp c track ha0 hQ4 anQ0 (hpars Q hQ).1 (hpars Q hQ).2 hcyc0
      refine ⟨fun a ha => ?_, hyp0.2⟩
      obtain ⟨haQ, hcyc⟩ := mem_filter.mp ha
      obtain ⟨haX, anQ⟩ := mem_sdiff.mp haQ
      exact (cycC_on_hyperbola X gp c track haX hQ4 anQ (hpars Q hQ).1 (hpars Q hQ).2 hcyc).1
    let P1 := P_set.filter (fun Q => mQ Q = mQ Q₀)
    have P1_le_153 : P1.card ≤ 153 := by
      have sub : P1 ⊆ (X.powersetCard 4).filter (fun Q =>
          ∃ u₁ u₂ u₃ u₄ : ℝ², Q = {u₁, u₂, u₃, u₄} ∧ u₁ + u₃ = u₂ + u₄ ∧ (1 / 2 : ℝ) • (u₁ + u₃) = mQ Q₀) := by
        intro Q hQ
        obtain ⟨hQP, hm⟩ := mem_filter.mp hQ
        exact mem_filter.mpr ⟨(mem_filter.mp hQP).1, b1 Q, b2 Q, b3 Q, b4 Q, (hpars Q hQP).1, (hpars Q hQP).2, hm⟩
      exact (card_le_card sub).trans (parallelograms_at_midpoint_le_153 X hX (mQ Q₀))
    have other_le_9 : ∀ Q ∈ P_set \ P1, (fib Q).card ≤ 9 := by
      intro Q hQ
      obtain ⟨hQP, hnot⟩ := mem_sdiff.mp hQ
      have hm_ne : mQ Q ≠ mQ Q₀ := fun k => hnot (mem_filter.mpr ⟨hQP, k⟩)
      have inter_le4 : (fib Q ∩ fib Q₀).card ≤ 4 := by
        by_contra! h5
        have subX : fib Q ∩ fib Q₀ ⊆ X := inter_subset_left.trans ((filter_subset _ _).trans sdiff_subset)
        have hQ_p := prop_on Q hQP
        have hQ0_p := prop_on Q₀ hQ0
        obtain ⟨lam, hlam, hpro⟩ := quad_vanish_five X gp (AQ Q₀) (BQ Q₀) (CQ Q₀) (mQ Q₀) hQ0_p.2
          (AQ Q) (BQ Q) (CQ Q) (mQ Q) hQ_p.2 (fib Q ∩ fib Q₀) subX h5
          (fun p hp => hQ0_p.1 p (mem_inter.mp hp).2) (fun p hp => hQ_p.1 p (mem_inter.mp hp).1)
        exact hm_ne (proportional_same_midpoint (AQ Q₀) (BQ Q₀) (CQ Q₀) (mQ Q₀)
          (AQ Q) (BQ Q) (CQ Q) (mQ Q) hQ_p.2 lam hlam hpro)
      have un_le : (fib Q \ fib Q₀).card ≤ 5 := by
        have sub : fib Q \ fib Q₀ ⊆ X \ fib Q₀ :=
          sdiff_subset_sdiff ((filter_subset _ _).trans sdiff_subset) Subset.rfl
        have sub0 : fib Q₀ ⊆ X := (filter_subset _ _).trans sdiff_subset
        have le37 := (card_le_card sub).trans (le_of_eq (card_sdiff_of_subset sub0))
        omega
      have part := card_inter_add_card_sdiff (fib Q) (fib Q₀)
      omega
    have sum_split : (∑ Q ∈ P_set, (fib Q).card) = (∑ Q ∈ P1, (fib Q).card) + ∑ Q ∈ P_set \ P1, (fib Q).card := by
      have d : Disjoint P1 (P_set \ P1) := disjoint_sdiff_self_right
      have eq : P1 ∪ (P_set \ P1) = P_set := union_sdiff_of_subset (filter_subset _ _)
      conv_lhs => rw [← eq]
      rw [sum_union d]
    have bA : ∑ Q ∈ P1, (fib Q).card ≤ 33 * P1.card := by
      calc _ ≤ ∑ _Q ∈ P1, 33 := sum_le_sum fun Q hQ => deg_le33 Q (mem_filter.mp hQ).1
        _ = 33 * P1.card := by rw [sum_const, smul_eq_mul, mul_comm]
    have bB : ∑ Q ∈ P_set \ P1, (fib Q).card ≤ 9 * (P_set.card - P1.card) := by
      calc _ ≤ ∑ _Q ∈ P_set \ P1, 9 := sum_le_sum other_le_9
        _ = 9 * (P_set \ P1).card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = 9 * (P_set.card - P1.card) := by rw [card_sdiff_of_subset (filter_subset _ _)]
    have P1_le_P : P1.card ≤ P_set.card := card_le_card (filter_subset _ _)
    have hP1M : P1.card ≤ M_set.card := P1_le_P.trans P_le_M
    rw [hIeq, sum_split]
    dsimp only [M_set] at P_le_M hP1M ⊢
    omega
  · left
    push Not at hbig
    rw [hIeq]
    calc ∑ Q ∈ P_set, (fib Q).card ≤ ∑ _Q ∈ P_set, 31 := sum_le_sum fun Q hQ => by have := hbig Q hQ; omega
      _ = 31 * P_set.card := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ 31 * M_set.card := Nat.mul_le_mul_left 31 P_le_M

end OMA.R1H3R1H1R1.Hyperbola


namespace OMA.R1H3R1H1R1.Extra
open Finset EuclideanGeometry Erdos827
open scoped Classical

private lemma dist_sq_two (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private lemma det_ne_zero {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {p₁ p₂ p₃ : ℝ²} (h₁ : p₁ ∈ X) (h₂ : p₂ ∈ X) (h₃ : p₃ ∈ X)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    (p₂ 0 - p₁ 0) * (p₃ 1 - p₁ 1) - (p₂ 1 - p₁ 1) * (p₃ 0 - p₁ 0) ≠ 0 := by
  intro hdet
  have hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set ℝ²) := gp.1 h₁ h₂ h₃ h12 h23 h13
  apply hnc
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p₁, p₂ - p₁, ?_⟩
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with hz1 | hz2 | hz3
  · refine ⟨0, ?_⟩; ext i; simp [hz1]
  · refine ⟨1, ?_⟩; ext i; simp [hz2, vadd_eq_add]
  · rw [hz3]
    by_cases hx : p₂ 0 - p₁ 0 = 0
    · have hy : p₂ 1 - p₁ 1 ≠ 0 := by
        intro hy; apply h12
        have h00 : p₁ 0 = p₂ 0 := by linarith
        have h11 : p₁ 1 = p₂ 1 := by linarith
        ext i; fin_cases i; exact h00; exact h11
      have hx3 : p₃ 0 - p₁ 0 = 0 := by
        rw [hx, zero_mul, zero_sub, neg_eq_zero] at hdet
        exact (mul_eq_zero.mp hdet).resolve_left hy
      let t1 := (p₃ 1 - p₁ 1) / (p₂ 1 - p₁ 1)
      refine ⟨t1, ?_⟩
      have hp0 : (t1 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
        simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        rw [hx, mul_zero, zero_add]; linarith
      have hp1 : (t1 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
        simp only [t1, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hy]; ring
      ext i; fin_cases i; exact hp0.symm; exact hp1.symm
    · let t0 := (p₃ 0 - p₁ 0) / (p₂ 0 - p₁ 0)
      refine ⟨t0, ?_⟩
      have hp0 : (t0 • (p₂ - p₁) +ᵥ p₁) 0 = p₃ 0 := by
        simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hx]; ring
      have hp1 : (t0 • (p₂ - p₁) +ᵥ p₁) 1 = p₃ 1 := by
        simp only [t0, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hx]; linarith
      ext i; fin_cases i; exact hp0.symm; exact hp1.symm

private lemma distinct4 {α : Type*} [DecidableEq α] {b₁ b₂ b₃ b₄ : α}
    (h : ({b₁, b₂, b₃, b₄} : Finset α).card = 4) :
    b₁ ≠ b₂ ∧ b₁ ≠ b₃ ∧ b₁ ≠ b₄ ∧ b₂ ≠ b₃ ∧ b₂ ≠ b₄ ∧ b₃ ≠ b₄ := by
  have k3 (x y z : α) : ({x, y, z} : Finset α).card ≤ 3 := card_le_three
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₁ b₄; omega
  · rw [insert_eq_of_mem (by simp)] at h; have := k3 b₂ b₃ b₁; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₂ b₄; omega
  · rw [insert_comm b₁ b₂, insert_eq_of_mem (by simp)] at h; have := k3 b₁ b₃ b₂; omega
  · have e : ({b₁, b₂, b₃, b₃} : Finset α) = {b₁, b₂, b₃} := by
      ext x; simp only [mem_insert, mem_singleton]; tauto
    rw [e] at h; have := k3 b₁ b₂ b₃; omega

private lemma two_distances {a b c d e : ℝ²} {r s : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d)
    (ha : dist c a = r) (hb : dist d a = r) (he : dist e a = r)
    (ha' : dist c b = s) (hb' : dist d b = s) (he' : dist e b = s) :
    e = c ∨ e = d :=
  eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hab hcd ha hb he ha' hb' he'

private lemma reflected_dist (p q x : ℝ²) :
    dist (p + q - x) p = dist x q := by
  rw [dist_comm x q, dist_eq_norm, dist_eq_norm]
  congr 1; abel

private lemma chord_sum {a b p q : ℝ²} {r : ℝ} (hab : a ≠ b) (hpq : p ≠ q)
    (hap : dist a p = r) (haq : dist a q = r)
    (hbp : dist b p = r) (hbq : dist b q = r) : a + b = p + q := by
  have swap (x : ℝ²) (hx : dist x p = r) (hy : dist x q = r) :
      p + q - x = a ∨ p + q - x = b := by
    apply two_distances hpq hab hap hbp ((reflected_dist p q x).trans hy) haq hbq
    rw [add_comm p q, reflected_dist, hx]
  rcases swap a hap haq with h | h
  · rcases swap b hbp hbq with k | k
    · exact (hab (by rw [← sub_right_inj (a := p + q)]; exact h.trans k.symm)).elim
    · exfalso; apply hab
      have H0 := congrArg (fun z : ℝ² => z 0) h
      have K0 := congrArg (fun z : ℝ² => z 0) k
      have H1 := congrArg (fun z : ℝ² => z 1) h
      have K1 := congrArg (fun z : ℝ² => z 1) k
      change p 0 + q 0 - a 0 = a 0 at H0
      change p 0 + q 0 - b 0 = b 0 at K0
      change p 1 + q 1 - a 1 = a 1 at H1
      change p 1 + q 1 - b 1 = b 1 at K1
      have e0 : a 0 = b 0 := by linarith
      have e1 : a 1 = b 1 := by linarith
      ext i; fin_cases i; exact e0; exact e1
  · rw [sub_eq_iff_eq_add] at h; rw [h, add_comm]

private lemma radius_unique_at_insert {E : Finset ℝ²} (hE : E.card = 2)
    {x : ℝ²} (hx : x ∉ E) {r s : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert x E) s) :
    r = s := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂
  by_cases he : c = d
  · exact (hc x (by simp)).symm.trans (he ▸ hd x (by simp))
  · exact False.elim (hx (by
      rcases two_distances he hab (hc a (by simp)) (hc b (by simp)) (hc x (by simp))
        (hd a (by simp)) (hd b (by simp)) (hd x (by simp)) with h | h <;> simp [h]))

private lemma three_insert_impossible {X E : Finset ℝ²}
    (hX : NoFourConcyclic (X : Set ℝ²)) (hEX : E ⊆ X) (hE : E.card = 2)
    {x y z : ℝ²} (hxX : x ∈ X) (hyX : y ∈ X) (hzX : z ∈ X)
    (hx : x ∉ E) (hy : y ∉ E) (hz : z ∉ E)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) {r : ℝ}
    (h₁ : OnCircleOfRadius (insert x E) r) (h₂ : OnCircleOfRadius (insert y E) r)
    (h₃ : OnCircleOfRadius (insert z E) r) : False := by
  have centers_ne {u v c : ℝ²} (huX : u ∈ X) (hvX : v ∈ X)
      (hu : u ∉ E) (hv : v ∉ E) (huv : u ≠ v)
      (huc : ∀ w ∈ insert u E, dist w c = r)
      (hvc : ∀ w ∈ insert v E, dist w c = r) : False := by
    apply hX (↑(insert u (insert v E)) : Set ℝ²)
    · intro w hw
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huX
      · obtain rfl | hw := Finset.mem_insert.mp hw
        · exact hvX
        · exact hEX hw
    · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [huv, hu]),
        Finset.card_insert_of_notMem hv, hE]
    · refine ⟨c, r, fun w hw => ?_⟩
      obtain rfl | hw := Finset.mem_insert.mp (Finset.mem_coe.mp hw)
      · exact huc _ (Finset.mem_insert_self ..)
      · exact hvc w hw
  obtain ⟨c, hc⟩ := h₁; obtain ⟨d, hd⟩ := h₂; obtain ⟨e, he⟩ := h₃
  have hcd : c ≠ d := fun hh => centers_ne hxX hyX hx hy hxy hc (hh ▸ hd)
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hE
  obtain h | h := two_distances hab hcd
    ((dist_comm _ _).trans (hc a (by simp))) ((dist_comm _ _).trans (hd a (by simp)))
    ((dist_comm _ _).trans (he a (by simp))) ((dist_comm _ _).trans (hc b (by simp)))
    ((dist_comm _ _).trans (hd b (by simp))) ((dist_comm _ _).trans (he b (by simp)))
  · exact centers_ne hxX hzX hx hz hxz hc (h ▸ he)
  · exact centers_ne hyX hzX hy hz hyz hd (h ▸ he)

private lemma radius_unique {T : Finset ℝ²} (hT : T.card = 3) {r s : ℝ}
    (hr : OnCircleOfRadius T r) (hs : OnCircleOfRadius T s) : r = s := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  have hE : (T.erase p).card = 2 := by have := Finset.card_erase_add_one hp; omega
  exact radius_unique_at_insert hE (notMem_erase p T)
    (by simpa [insert_erase hp] using hr) (by simpa [insert_erase hp] using hs)

private lemma exists_radius {X : Finset ℝ²} (hX : NonTrilinear (X : Set ℝ²)) {T : Finset ℝ²}
    (hT : T ⊆ X) (h3 : T.card = 3) : ∃ r, OnCircleOfRadius T r := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp h3
  have hcol : ¬ Collinear ℝ ({a, b, c} : Set ℝ²) :=
    hX (hT (by simp)) (hT (by simp)) (hT (by simp)) hab hbc hac
  have hind : AffineIndependent ℝ ![a, b, c] := affineIndependent_iff_not_collinear_set.mpr hcol
  obtain ⟨cs, ⟨_, hcs⟩, _⟩ := hind.existsUnique_dist_eq
  refine ⟨cs.radius, cs.center, fun p hp => ?_⟩
  have hp' : p ∈ Set.range ![a, b, c] := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  exact EuclideanGeometry.mem_sphere.mp (hcs hp')

private lemma four_not_on_one {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (o : ℝ²) (r : ℝ) (ao : dist a o = r) (bo : dist b o = r)
    (co : dist c o = r) (do' : dist d o = r) : False := by
  apply gp.2 (({a, b, c, d} : Finset ℝ²) : Set ℝ²) m
  · simp [ab, ac, ad, bc, bd, cd]
  · refine ⟨o, r, fun x hx => ?_⟩
    simp only [mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

lemma fan_degree {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a : ℝ²} (ha : a ∈ X) (r : ℝ) (b : ℝ²) :
    ((((X.erase a).powersetCard 2).filter
      (fun P => OnCircleOfRadius (insert a P) r)).filter (b ∈ ·)).card ≤ 2 := by
  let L := ((X.erase a).powersetCard 2).filter (fun P => OnCircleOfRadius (insert a P) r)
  change (L.filter (b ∈ ·)).card ≤ 2
  by_cases hb : b ∈ X.erase a
  · have hba : b ≠ a := (mem_erase.mp hb).1
    have hbX : b ∈ X := (mem_erase.mp hb).2
    let E : Finset ℝ² := {a, b}
    have hEX : E ⊆ X := insert_subset ha (singleton_subset_iff.mpr hbX)
    have hEc : E.card = 2 := card_pair hba.symm
    let T := (X \ E).filter (fun z => OnCircleOfRadius (insert z E) r)
    have hT : T.card ≤ 2 := by
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := two_lt_card_iff.mp hlt
      obtain ⟨hxE, hxr⟩ := mem_filter.mp hx
      obtain ⟨hyE, hyr⟩ := mem_filter.mp hy
      obtain ⟨hzE, hzr⟩ := mem_filter.mp hz
      exact three_insert_impossible gp.2 hEX hEc (mem_sdiff.mp hxE).1 (mem_sdiff.mp hyE).1
        (mem_sdiff.mp hzE).1 (mem_sdiff.mp hxE).2 (mem_sdiff.mp hyE).2 (mem_sdiff.mp hzE).2
        hxy hxz hyz hxr hyr hzr
    have hsub : L.filter (b ∈ ·) ⊆ T.image (fun z => ({b, z} : Finset ℝ²)) := by
      intro P hP
      obtain ⟨hPL, hbP⟩ := mem_filter.mp hP
      obtain ⟨hP2, hPr⟩ := mem_filter.mp hPL
      obtain ⟨hPsub, hPc⟩ := mem_powersetCard.mp hP2
      obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hPc
      rcases (show b = u ∨ b = v by simpa using hbP) with rfl | rfl
      · have hv := mem_erase.mp (hPsub (show v ∈ ({b, v} : Finset ℝ²) by simp))
        refine mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv.2, by simp [E, hv.1, huv.symm]⟩, ?_⟩, rfl⟩
        have heq : insert v E = insert a ({b, v} : Finset ℝ²) := by
          ext t; simp [E]; tauto
        rwa [heq]
      · have hu := mem_erase.mp (hPsub (show u ∈ ({u, b} : Finset ℝ²) by simp))
        refine mem_image.mpr ⟨u, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu.2, by simp [E, hu.1, huv]⟩, ?_⟩,
          pair_comm b u⟩
        have heq : insert u E = insert a ({u, b} : Finset ℝ²) := by
          ext t; simp [E]; tauto
        rwa [heq]
    exact (card_le_card hsub).trans (card_image_le.trans hT)
  · have hempty : L.filter (b ∈ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro P hP
      obtain ⟨hPL, hbP⟩ := mem_filter.mp hP
      exact hb ((mem_powersetCard.mp (mem_filter.mp hPL).1).1 hbP)
    simp [hempty]

private lemma complete_block {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {a b c d : ℝ²} (m : ({a, b, c, d} : Finset ℝ²) ⊆ X)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    {r : ℝ} (abc : OnCircleOfRadius {a, b, c} r)
    (abd : OnCircleOfRadius {a, b, d} r) (acd : OnCircleOfRadius {a, c, d} r) :
    OnCircleOfRadius {b, c, d} r := by
  obtain ⟨o, ho⟩ := abc; obtain ⟨p, hp⟩ := abd; obtain ⟨q, hq⟩ := acd
  have ao := ho a (by simp); have bo := ho b (by simp); have co := ho c (by simp)
  have ap := hp a (by simp); have bp := hp b (by simp); have dp := hp d (by simp)
  have aq := hq a (by simp); have cq := hq c (by simp); have dq := hq d (by simp)
  have distinct := four_not_on_one gp m ab ac ad bc bd cd
  have op : o ≠ p := fun h => distinct o r ao bo co (h ▸ dp)
  have oq : o ≠ q := fun h => distinct o r ao bo co (h ▸ dq)
  have pq : p ≠ q := fun h => distinct p r ap bp (h ▸ cq) dp
  have hab := chord_sum ab op ao ap bo bp
  have hac := chord_sum ac oq ao aq co cq
  have had := chord_sum ad pq ap aq dp dq
  have hP : p = a + b - o := by rw [hab]; abel
  have hQ : q = a + c - o := by rw [hac]; abel
  have hD : d = a + b + c - (o + o) := by
    calc d = (a + d) - a := by abel
      _ = _ := by rw [had, hP, hQ]; abel
  refine ⟨b + c - o, fun x hx => ?_⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with hx | hx | hx <;> subst x
  · rw [dist_comm, reflected_dist, dist_comm, co]
  · rw [dist_comm, add_comm b c, reflected_dist, dist_comm, bo]
  · rw [hD, dist_eq_norm]; convert ao using 1; rw [dist_eq_norm]; congr 1; abel

lemma saturated {X K : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hKX : K ⊆ X) (hKc : K.card = 4) {r : ℝ}
    (faces : ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r) :
    ∀ P ⊆ K, P.card = 2 → ∀ z ∈ X \ K, ¬ OnCircleOfRadius (insert z P) r := by
  intro P hPK hPc z hz hzr
  have hrest : (K \ P).card = 2 := by rw [card_sdiff_of_subset hPK, hKc, hPc]
  obtain ⟨x, y, hxy, hKP⟩ := card_eq_two.mp hrest
  have hxK : x ∈ K := (mem_sdiff.mp (hKP ▸ by simp : x ∈ K \ P)).1
  have hxP : x ∉ P := (mem_sdiff.mp (hKP ▸ by simp : x ∈ K \ P)).2
  have hyK : y ∈ K := (mem_sdiff.mp (hKP ▸ by simp : y ∈ K \ P)).1
  have hyP : y ∉ P := (mem_sdiff.mp (hKP ▸ by simp : y ∈ K \ P)).2
  have hzX : z ∈ X := (mem_sdiff.mp hz).1
  have hzK : z ∉ K := (mem_sdiff.mp hz).2
  have hzP : z ∉ P := fun h => hzK (hPK h)
  have hxz : x ≠ z := fun h => hzK (h ▸ hxK)
  have hyz : y ≠ z := fun h => hzK (h ▸ hyK)
  have hxr : OnCircleOfRadius (insert x P) r :=
    faces (insert x P) (insert_subset hxK hPK) (by rw [card_insert_of_notMem hxP, hPc])
  have hyr : OnCircleOfRadius (insert y P) r :=
    faces (insert y P) (insert_subset hyK hPK) (by rw [card_insert_of_notMem hyP, hPc])
  exact three_insert_impossible gp.2 (hPK.trans hKX) hPc (hKX hxK) (hKX hyK) hzX
    hxP hyP hzP hxy hxz hyz hxr hyr hzr

lemma outside_pairs_396 {X K : Finset ℝ²} (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) (hKX : K ⊆ X) (hKc : K.card = 4) (r : ℝ) :
    396 ≤ (((X \ K).powersetCard 2).filter
      (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r)).card := by
  let W := X \ K
  have hWc : W.card = 33 := by rw [card_sdiff_of_subset hKX, hX, hKc]
  let Bad (w : ℝ²) := (W.powersetCard 2).filter (fun P => OnCircleOfRadius (insert w P) r)
  have hBad_le (w : ℝ²) (hw : w ∈ K) : (Bad w).card ≤ 33 := by
    have hsub : Bad w ⊆ ((X.erase w).powersetCard 2).filter
        (fun P => OnCircleOfRadius (insert w P) r) := by
      intro P hP
      obtain ⟨hP2, hPr⟩ := mem_filter.mp hP
      obtain ⟨hPW, hPc⟩ := mem_powersetCard.mp hP2
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hPc⟩, hPr⟩
      intro x hx
      have hxW := mem_sdiff.mp (hPW hx)
      exact mem_erase.mpr ⟨fun he => hxW.2 (he ▸ hw), hxW.1⟩
    have hdeg (x : ℝ²) : ((Bad w).filter (x ∈ ·)).card ≤ 2 :=
      (card_le_card (filter_subset_filter _ hsub)).trans (fan_degree gp (hKX hw) r x)
    have hsum1 : ∑ P ∈ Bad w, P.card = 2 * (Bad w).card := by
      rw [sum_congr rfl (fun P hP => (mem_powersetCard.mp (mem_filter.mp hP).1).2),
        sum_const, smul_eq_mul, mul_comm]
    have hsum2 : ∑ P ∈ Bad w, P.card = ∑ x ∈ W, ((Bad w).filter (x ∈ ·)).card := by
      have h1 : ∀ P ∈ Bad w, P.card = ∑ x ∈ W, if x ∈ P then 1 else 0 := by
        intro P hP
        have hPW := (mem_powersetCard.mp (mem_filter.mp hP).1).1
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hPW]
      rw [sum_congr rfl h1, sum_comm]
      exact sum_congr rfl fun x _ => by rw [← card_filter]
    have hsum3 : ∑ x ∈ W, ((Bad w).filter (x ∈ ·)).card ≤ ∑ _x ∈ W, 2 :=
      sum_le_sum fun x _ => hdeg x
    simp only [sum_const, smul_eq_mul, hWc] at hsum3
    omega
  have hU_le : (K.biUnion Bad).card ≤ 132 := by
    calc (K.biUnion Bad).card ≤ ∑ w ∈ K, (Bad w).card := card_biUnion_le
      _ ≤ ∑ _w ∈ K, 33 := sum_le_sum hBad_le
      _ = 132 := by simp [hKc]
  have htot : (W.powersetCard 2).card = 528 := by rw [card_powersetCard, hWc]; decide
  have hfilt : (W.powersetCard 2).filter (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r) =
      W.powersetCard 2 \ K.biUnion Bad := by
    ext P
    simp only [mem_filter, mem_sdiff, mem_biUnion, Bad]
    constructor
    · rintro ⟨hP, hno⟩; exact ⟨hP, fun ⟨w, hw, _, hr⟩ => hno w hw hr⟩
    · rintro ⟨hP, hno⟩; exact ⟨hP, fun w hw hr => hno ⟨w, hw, hP, hr⟩⟩
  have hsubU : K.biUnion Bad ⊆ W.powersetCard 2 :=
    biUnion_subset.mpr fun _ _ => filter_subset _ _
  rw [hfilt, card_sdiff_of_subset hsubU, htot]
  omega

-- Matching lemmas for triangle-free fans of max degree <= 2 (from R1.H3.R1)

private lemma closedNb_le {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    {e : Finset α} (he : e ∈ F) (sz : e.card = 2) :
    (F.filter (fun nb => ¬ Disjoint e nb)).card ≤ 3 := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp sz
  let A := F.filter (x ∈ ·)
  let B := F.filter (y ∈ ·)
  have eq : F.filter (fun nb => ¬ Disjoint ({x, y} : Finset α) nb) = A ∪ B := by
    ext f
    constructor
    · intro h
      obtain ⟨hf, nd⟩ := mem_filter.mp h
      obtain ⟨z, hz, zf⟩ := not_disjoint_iff.mp nd
      rcases (show z = x ∨ z = y by simpa using hz) with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨hf, zf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hf, zf⟩)
    · intro h
      rcases mem_union.mp h with h | h
      · obtain ⟨hf, xf⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hf, not_disjoint_iff.mpr ⟨x, by simp, xf⟩⟩
      · obtain ⟨hf, yf⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hf, not_disjoint_iff.mpr ⟨y, by simp, yf⟩⟩
  have common : ({x, y} : Finset α) ∈ A ∩ B :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨he, by simp⟩, mem_filter.mpr ⟨he, by simp⟩⟩
  have pos := card_pos.mpr ⟨_, common⟩
  have h := card_union_add_card_inter A B
  have ha : A.card ≤ 2 := deg x
  have hb : B.card ≤ 2 := deg y
  rw [eq]; omega

private lemma cheap_pair {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (size : 3 ≤ F.card)
    (sz : ∀ e ∈ F, e.card = 2) (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    (free : ∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, e ≠ f → e ≠ g → f ≠ g →
      ¬ Disjoint e f → ¬ Disjoint e g → Disjoint f g) :
    ∃ e ∈ F, ∃ f ∈ F, Disjoint e f ∧
      ((F.filter fun nb => ¬ Disjoint e nb) ∪ (F.filter fun nb => ¬ Disjoint f nb)).card ≤ 5 := by
  by_cases rich : ∃ c ∈ F, 3 ≤ (F.filter fun nb => ¬ Disjoint c nb).card
  · obtain ⟨c, hc, h⟩ := rich
    have h' := card_erase_add_one (a := c) (s := F.filter fun nb => ¬ Disjoint c nb)
    have selfmem : c ∈ F.filter fun nb => ¬ Disjoint c nb := mem_filter.mpr ⟨hc, by
      simpa [disjoint_self_iff_empty] using (card_pos.mp (by rw [sz c hc]; decide)).ne_empty⟩
    obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.mp
      (show 1 < ((F.filter fun nb => ¬ Disjoint c nb).erase c).card by have := h' selfmem; omega)
    obtain ⟨hec, he⟩ := mem_erase.mp he
    obtain ⟨hfc, hf⟩ := mem_erase.mp hf
    obtain ⟨he, ce⟩ := mem_filter.mp he
    obtain ⟨hf, cf⟩ := mem_filter.mp hf
    refine ⟨e, he, f, hf, free c hc e he f hf hec.symm hfc.symm hef ce cf, ?_⟩
    have common : c ∈ (F.filter fun nb => ¬ Disjoint e nb) ∩ (F.filter fun nb => ¬ Disjoint f nb) :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨hc, fun d => ce d.symm⟩, mem_filter.mpr ⟨hc, fun d => cf d.symm⟩⟩
    have pos := card_pos.mpr ⟨_, common⟩
    have h₁ := closedNb_le F deg he (sz e he)
    have h₂ := closedNb_le F deg hf (sz f hf)
    have := card_union_add_card_inter (F.filter fun nb => ¬ Disjoint e nb)
      (F.filter fun nb => ¬ Disjoint f nb)
    omega
  · push Not at rich
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < F.card by omega)
    have ne : ¬ F ⊆ F.filter fun nb => ¬ Disjoint e nb := fun hh => by
      have := card_le_card hh; have := rich e he; omega
    obtain ⟨f, hf, away⟩ := not_subset.mp ne
    have dis : Disjoint e f := by simpa [hf] using away
    refine ⟨e, he, f, hf, dis, ?_⟩
    have := card_union_le (F.filter fun nb => ¬ Disjoint e nb) (F.filter fun nb => ¬ Disjoint f nb)
    have := rich e he; have := rich f hf; omega

private lemma matching_pairs {α : Type*} [DecidableEq α] (k : ℕ) (F : Finset (Finset α))
    (size : 5 * k ≤ F.card + 2) (sz : ∀ e ∈ F, e.card = 2)
    (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    (free : ∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, e ≠ f → e ≠ g → f ≠ g →
      ¬ Disjoint e f → ¬ Disjoint e g → Disjoint f g) :
    ∃ M ⊆ F, M.card = 2 * k ∧ (M : Set (Finset α)).Pairwise Disjoint := by
  induction k generalizing F with
  | zero => exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨e, he, f, hf, dis, cap⟩ := cheap_pair F (by omega) sz deg free
    let U := (F.filter fun nb => ¬ Disjoint e nb) ∪ (F.filter fun nb => ¬ Disjoint f nb)
    let G := F \ U
    have hG : G ⊆ F := sdiff_subset
    have hU : U ⊆ F := union_subset (filter_subset ..) (filter_subset ..)
    have budget : 5 * k ≤ G.card + 2 := by
      change 5 * k ≤ (F \ U).card + 2
      rw [card_sdiff_of_subset hU]
      change U.card ≤ 5 at cap
      omega
    obtain ⟨M, hM, szM, ind⟩ := ih G budget (fun x hx => sz x (hG hx))
      (fun x => (card_le_card (filter_subset_filter _ hG)).trans (deg x))
      (fun _ h₁ _ h₂ _ h₃ => free _ (hG h₁) _ (hG h₂) _ (hG h₃))
    have clear (x) (hx : x ∈ M) : Disjoint e x ∧ Disjoint f x := by
      have hs := mem_sdiff.mp (hM hx)
      simpa [U, hs.1] using hs.2
    have selfne (u) (hu : u ∈ F) : ¬ Disjoint u u := by
      simpa [disjoint_self_iff_empty] using (card_pos.mp (by rw [sz u hu]; decide)).ne_empty
    have ef : e ≠ f := fun eq => selfne f hf (eq ▸ dis)
    have en : e ∉ M := fun h => selfne e he (clear e h).1
    have fn' : f ∉ M := fun h => selfne f hf (clear f h).2
    refine ⟨insert e (insert f M), insert_subset he (insert_subset hf (hM.trans hG)), ?_, ?_⟩
    · rw [card_insert_of_notMem (by simp [ef, en]), card_insert_of_notMem fn', szM]; omega
    · intro u hu v hv hne
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hu hv
      rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
      all_goals first | exact (hne rfl).elim | exact dis | exact dis.symm |
        exact (clear _ hv).1 | exact (clear _ hv).2 | exact (clear _ hu).1.symm |
        exact (clear _ hu).2.symm | exact ind hu hv hne

private lemma intersecting_triple {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (sz : ∀ e ∈ F, e.card = 2) (deg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2)
    {e f g : Finset α} (he : e ∈ F) (hf : f ∈ F) (hg : g ∈ F)
    (ef : e ≠ f) (eg : e ≠ g) (fg : f ≠ g)
    (i : ¬ Disjoint e f) (j : ¬ Disjoint e g) (k : ¬ Disjoint f g) :
    ∃ x y z : α, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ {x, y} ∈ F ∧ {x, z} ∈ F ∧ {y, z} ∈ F := by
  obtain ⟨x, xe, xf⟩ := not_disjoint_iff.mp i
  obtain ⟨y, ye, yg⟩ := not_disjoint_iff.mp j
  obtain ⟨z, zf, zg⟩ := not_disjoint_iff.mp k
  have no (t : α) (te : t ∈ e) (tf : t ∈ f) (tg : t ∈ g) : False := by
    have h : 2 < (F.filter (t ∈ ·)).card := two_lt_card_iff.mpr
      ⟨e, f, g, mem_filter.mpr ⟨he, te⟩, mem_filter.mpr ⟨hf, tf⟩, mem_filter.mpr ⟨hg, tg⟩, ef, eg, fg⟩
    exact (Nat.not_lt_of_ge (deg t)) h
  have xy : x ≠ y := fun h => no y ye (h ▸ xf) yg
  have xz : x ≠ z := fun h => no z (h ▸ xe) zf zg
  have yz : y ≠ z := fun h => no z (h ▸ ye) zf zg
  have identify {u v : α} {E : Finset α} (ne : u ≠ v) (uE : u ∈ E) (vE : v ∈ E)
      (hE : E ∈ F) : ({u, v} : Finset α) ∈ F := by
    have eq : ({u, v} : Finset α) = E := eq_of_subset_of_card_le
      (insert_subset uE (singleton_subset_iff.mpr vE)) (by rw [card_pair ne, sz E hE])
    exact eq.symm ▸ hE
  exact ⟨x, y, z, xy, xz, yz, identify xy xe ye he, identify xz xf zf hf, identify yz yg zg hg⟩

lemma matching_six_of_no_K4 {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    (hnoK4 : ∀ K ⊆ X, K.card = 4 → ∀ t : ℝ, ¬ ∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T t)
    {a : ℝ²} (ha : a ∈ X) (r : ℝ)
    (hr : 13 ≤ (((X.erase a).powersetCard 2).filter
      (fun P => OnCircleOfRadius (insert a P) r)).card) :
    ∃ M ⊆ ((X.erase a).powersetCard 2).filter (fun P => OnCircleOfRadius (insert a P) r),
      M.card = 6 ∧ (M : Set (Finset ℝ²)).Pairwise Disjoint := by
  let F := ((X.erase a).powersetCard 2).filter (fun P => OnCircleOfRadius (insert a P) r)
  have hsz : ∀ e ∈ F, e.card = 2 := fun e he => (mem_powersetCard.mp (mem_filter.mp he).1).2
  have hdeg : ∀ x, (F.filter (x ∈ ·)).card ≤ 2 := fan_degree gp ha r
  have hfree : ∀ e ∈ F, ∀ f ∈ F, ∀ g ∈ F, e ≠ f → e ≠ g → f ≠ g →
      ¬ Disjoint e f → ¬ Disjoint e g → Disjoint f g := by
    intro e he f hf g hg ef eg fg i j
    by_contra k
    obtain ⟨b, c, d, hbc, hbd, hcd, h1, h2, h3⟩ :=
      intersecting_triple hsz hdeg he hf hg ef eg fg i j k
    have hmem {E : Finset ℝ²} (hE : E ∈ F) : E ⊆ X.erase a :=
      (mem_powersetCard.mp (mem_filter.mp hE).1).1
    have hb := mem_erase.mp (hmem h1 (show b ∈ ({b, c} : Finset ℝ²) by simp))
    have hc := mem_erase.mp (hmem h1 (show c ∈ ({b, c} : Finset ℝ²) by simp))
    have hd := mem_erase.mp (hmem h2 (show d ∈ ({b, d} : Finset ℝ²) by simp))
    let K : Finset ℝ² := {a, b, c, d}
    have hKX : K ⊆ X := insert_subset ha (insert_subset hb.2
      (insert_subset hc.2 (singleton_subset_iff.mpr hd.2)))
    have hKc : K.card = 4 := by simp [K, hb.1.symm, hc.1.symm, hd.1.symm, hbc, hbd, hcd]
    have habc : OnCircleOfRadius {a, b, c} r := (mem_filter.mp h1).2
    have habd : OnCircleOfRadius {a, b, d} r := (mem_filter.mp h2).2
    have hacd : OnCircleOfRadius {a, c, d} r := (mem_filter.mp h3).2
    have hbcd : OnCircleOfRadius {b, c, d} r :=
      complete_block gp hKX hb.1.symm hc.1.symm hd.1.symm hbc hbd hcd habc habd hacd
    apply hnoK4 K hKX hKc r
    intro T hTK hTc
    have hgap : (K \ T).card = 1 := by rw [card_sdiff_of_subset hTK, hKc, hTc]
    obtain ⟨x, hx⟩ := card_eq_one.mp hgap
    have hxKT : x ∈ K \ T := by rw [hx]; simp
    have hxK := (mem_sdiff.mp hxKT).1
    have hxT := (mem_sdiff.mp hxKT).2
    have hT_eq : T = K.erase x := by
      ext y; constructor
      · intro hy; exact mem_erase.mpr ⟨fun h => hxT (h ▸ hy), hTK hy⟩
      · intro hy
        obtain ⟨hne, hyK⟩ := mem_erase.mp hy
        by_contra hyT
        have : y ∈ K \ T := mem_sdiff.mpr ⟨hyK, hyT⟩
        rw [hx] at this
        exact hne (mem_singleton.mp this)
    rw [hT_eq]
    have hopt : x = a ∨ x = b ∨ x = c ∨ x = d := by simpa [K] using hxK
    rcases hopt with hopt | hopt | hopt | hopt <;> subst x
    · simpa only [K, erase_insert (show a ∉ ({b, c, d} : Finset ℝ²) by
        simp [hb.1.symm, hc.1.symm, hd.1.symm])] using hbcd
    · simpa only [K, erase_insert_of_ne hb.1.symm, erase_insert (show b ∉ ({c, d} : Finset ℝ²) by
        simp [hbc, hbd])] using hacd
    · simpa only [K, erase_insert_of_ne hc.1.symm, erase_insert_of_ne hbc,
        erase_insert (show c ∉ ({d} : Finset ℝ²) by simp [hcd])] using habd
    · simpa only [K, erase_insert_of_ne hd.1.symm, erase_insert_of_ne hbd,
        erase_insert_of_ne hcd, erase_singleton, insert_empty] using habc
  change 13 ≤ F.card at hr
  exact matching_pairs 3 F (by omega) hsz hdeg hfree

-- Deficit and bad four-set arithmetic

private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] :
    ∀ n : ℕ, ∀ s : Finset α, s.card = n →
      ∀ f : α → α, (∀ x ∈ s, f x ∈ s ∧ f (f x) = x ∧ f x ≠ x) → 2 ∣ s.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro s hs f hf
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hfx, hffx, hne_fx⟩ := hf x hx
      let s' := (s.erase x).erase (f x)
      have hfx_in : f x ∈ s.erase x := mem_erase.mpr ⟨hne_fx, hfx⟩
      have hcard' : s'.card + 2 = s.card := by
        have h1 := card_erase_add_one hfx_in
        have h2 := card_erase_add_one hx
        change ((s.erase x).erase (f x)).card + 2 = s.card
        omega
      have hf' : ∀ y ∈ s', f y ∈ s' ∧ f (f y) = y ∧ f y ≠ y := by
        intro y hy
        have hy1 := mem_erase.mp hy
        have hy2 := mem_erase.mp hy1.2
        obtain ⟨hfy, hffy, hney⟩ := hf y hy2.2
        refine ⟨mem_erase.mpr ⟨fun h => hy2.1 ?_, mem_erase.mpr ⟨fun h => hy1.1 ?_, hfy⟩⟩,
          hffy, hney⟩
        · have := congrArg f h; rwa [hffy, hffx] at this
        · have := congrArg f h; rw [hffy] at this; exact this
      have hdvd : 2 ∣ s'.card := ih s'.card (by omega) s' rfl f hf'
      obtain ⟨k, hk⟩ := hdvd
      exact ⟨k + 1, by omega⟩
    · rw [not_nonempty_iff_eq_empty.mp hne]; simp

lemma adj_le_34 {X : Finset ℝ²} (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) {P : Finset ℝ²} (hP : P ∈ X.powersetCard 2) :
    ((((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (P ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤ 34 := by
  obtain ⟨hPX, hPc⟩ := mem_powersetCard.mp hP
  let S := (X.powersetCard 3).filter (P ⊆ ·)
  let Q := (S ×ˢ S).filter (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)
  change Q.card ≤ 34
  have hS_eq : S = (X \ P).image (fun z => insert z P) := by
    ext T; simp only [S, mem_filter, mem_powersetCard, mem_image, mem_sdiff]
    constructor
    · rintro ⟨⟨hTX, hTc⟩, hPT⟩
      have h1 : (T \ P).card = 1 := by rw [card_sdiff_of_subset hPT, hTc, hPc]
      obtain ⟨z, hz⟩ := card_eq_one.mp h1
      have hzTP : z ∈ T \ P := by rw [hz]; simp
      refine ⟨z, ⟨hTX (mem_sdiff.mp hzTP).1, (mem_sdiff.mp hzTP).2⟩, ?_⟩
      ext w; simp only [mem_insert]
      constructor
      · rintro (rfl | hw)
        · exact (mem_sdiff.mp hzTP).1
        · exact hPT hw
      · intro hw
        by_cases hwP : w ∈ P
        · exact Or.inr hwP
        · have : w ∈ T \ P := mem_sdiff.mpr ⟨hw, hwP⟩
          rw [hz] at this; exact Or.inl (mem_singleton.mp this)
    · rintro ⟨z, ⟨hzX, hzP⟩, rfl⟩
      exact ⟨⟨insert_subset hzX hPX, by rw [card_insert_of_notMem hzP, hPc]⟩, subset_insert z P⟩
  have hSc : S.card ≤ 35 := by
    rw [hS_eq]
    calc ((X \ P).image (fun z => insert z P)).card ≤ (X \ P).card := card_image_le
      _ = 35 := by rw [card_sdiff_of_subset hPX, hX, hPc]
  have hQ_le : Q.card ≤ S.card := by
    apply card_le_card_of_injOn Prod.fst (fun x hx => (mem_product.mp (mem_filter.mp hx).1).1)
    intro x hx y hy hxy
    have hxf := mem_filter.mp hx
    have hyf := mem_filter.mp hy
    change x.1 = y.1 at hxy
    by_contra hne
    have h2ne : x.2 ≠ y.2 := fun h => hne (Prod.ext hxy h)
    have h1 := mem_filter.mp (mem_product.mp hxf.1).1
    have h2 := mem_filter.mp (mem_product.mp hxf.1).2
    have h3 := mem_filter.mp (mem_product.mp hyf.1).2
    have h1m := hS_eq ▸ (mem_product.mp hxf.1).1
    have h2m := hS_eq ▸ (mem_product.mp hxf.1).2
    have h3m := hS_eq ▸ (mem_product.mp hyf.1).2
    obtain ⟨z1, hz1, hz1e⟩ := mem_image.mp h1m
    obtain ⟨z2, hz2, hz2e⟩ := mem_image.mp h2m
    obtain ⟨z3, hz3, hz3e⟩ := mem_image.mp h3m
    obtain ⟨r1, hr1a, hr1b⟩ := hxf.2.2
    obtain ⟨r2, hr2a, hr2b⟩ := hyf.2.2
    have hrr : r1 = r2 := radius_unique (mem_powersetCard.mp h1.1).2 hr1a (hxy ▸ hr2a)
    subst r2
    have h12 : z1 ≠ z2 := fun h => hxf.2.1 (by rw [← hz2e, ← hz1e, h])
    have h13 : z1 ≠ z3 := fun h => hyf.2.1 (by rw [← hz3e, ← hxy, ← hz1e, h])
    have h23 : z2 ≠ z3 := fun h => h2ne (by rw [← hz2e, ← hz3e, h])
    exact three_insert_impossible gp.2 hPX hPc
      (mem_sdiff.mp hz1).1 (mem_sdiff.mp hz2).1 (mem_sdiff.mp hz3).1
      (mem_sdiff.mp hz1).2 (mem_sdiff.mp hz2).2 (mem_sdiff.mp hz3).2
      h12 h13 h23 (hz1e.symm ▸ hr1a) (hz2e.symm ▸ hr1b) (hz3e.symm ▸ hr2b)
  have heven : 2 ∣ Q.card := by
    apply even_card_of_fpf_involution Q.card Q rfl (fun x => (x.2, x.1))
    intro x hx
    obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hx
    obtain ⟨h1, h2⟩ := mem_product.mp hmem
    refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, r, hr2, hr1⟩, rfl, ?_⟩
    intro heq
    exact hne (congrArg Prod.fst heq)
  omega

lemma two_D_le_adj {X : Finset ℝ²} :
    2 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card ≤
    ∑ P ∈ X.powersetCard 2,
      ((((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (P ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card := by
  let Bad4 := (X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)
  let adjS (P : Finset ℝ²) :=
    (((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (P ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)
  have hex (Q : Finset ℝ²) (hQ : Q ∈ Bad4) :
      ∃ P ∈ X.powersetCard 2, ∃ T₁ T₂ : Finset ℝ²,
        (T₁, T₂) ∈ adjS P ∧ T₁ ∪ T₂ = Q := by
    obtain ⟨hQ4, hbad⟩ := mem_filter.mp hQ
    obtain ⟨hQX, hQc⟩ := mem_powersetCard.mp hQ4
    unfold HasDistinctCircumradii at hbad
    push Not at hbad
    obtain ⟨T₁, h1Q, T₂, h2Q, h1c, h2c, h12, r, hr1, hr2⟩ := hbad
    have hsub : T₁ ∪ T₂ ⊆ Q := union_subset h1Q h2Q
    have hlt : 3 < (T₁ ∪ T₂).card := by
      by_contra hle
      exact h12 ((eq_of_subset_of_card_le subset_union_left (by omega)).trans
        (eq_of_subset_of_card_le subset_union_right (by omega)).symm)
    have hfull : T₁ ∪ T₂ = Q := eq_of_subset_of_card_le hsub (by have := card_le_card hsub; omega)
    have hintc : (T₁ ∩ T₂).card = 2 := by
      have := card_union_add_card_inter T₁ T₂; rw [hfull, hQc, h1c, h2c] at this; omega
    refine ⟨T₁ ∩ T₂, mem_powersetCard.mpr ⟨inter_subset_left.trans (h1Q.trans hQX), hintc⟩,
      T₁, T₂, mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h1Q.trans hQX, h1c⟩, inter_subset_left⟩,
         mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h2Q.trans hQX, h2c⟩, inter_subset_right⟩⟩,
        h12.symm, r, hr1, hr2⟩, hfull⟩
  let E_all := (X.powersetCard 2).sigma adjS
  let g (Q : Finset ℝ²) : Finset (Σ _P : Finset ℝ², Finset ℝ² × Finset ℝ²) :=
    if h : Q ∈ Bad4 then
      let P := (hex Q h).choose
      let T₁ := (hex Q h).choose_spec.2.choose
      let T₂ := (hex Q h).choose_spec.2.choose_spec.choose
      {⟨P, (T₁, T₂)⟩, ⟨P, (T₂, T₁)⟩}
    else ∅
  have hg_sub : Bad4.biUnion g ⊆ E_all := by
    intro e he
    obtain ⟨Q, hQ, heQ⟩ := mem_biUnion.mp he
    simp only [g, dif_pos hQ, mem_insert, mem_singleton] at heQ
    set P := (hex Q hQ).choose
    have hP := (hex Q hQ).choose_spec.1
    set T₁ := (hex Q hQ).choose_spec.2.choose
    set T₂ := (hex Q hQ).choose_spec.2.choose_spec.choose
    have hspec := (hex Q hQ).choose_spec.2.choose_spec.choose_spec
    rcases heQ with rfl | rfl
    · exact mem_sigma.mpr ⟨hP, hspec.1⟩
    · obtain ⟨hprod, hne, r, hr1, hr2⟩ := mem_filter.mp hspec.1
      obtain ⟨h1, h2⟩ := mem_product.mp hprod
      exact mem_sigma.mpr ⟨hP, mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, r, hr2, hr1⟩⟩
  have hg_card (Q : Finset ℝ²) (hQ : Q ∈ Bad4) : (g Q).card = 2 := by
    simp only [g, dif_pos hQ]
    have hspec := (hex Q hQ).choose_spec.2.choose_spec.choose_spec
    have hne := (mem_filter.mp hspec.1).2.1
    apply card_pair
    intro heq
    have h2 : ((hex Q hQ).choose_spec.2.choose, (hex Q hQ).choose_spec.2.choose_spec.choose) =
        ((hex Q hQ).choose_spec.2.choose_spec.choose, (hex Q hQ).choose_spec.2.choose) :=
      eq_of_heq (Sigma.mk.inj heq).2
    exact hne (congrArg Prod.fst h2).symm
  have hg_disj : (Bad4 : Set (Finset ℝ²)).PairwiseDisjoint g := by
    intro Q₁ hQ₁ Q₂ hQ₂ hne
    change Disjoint (g Q₁) (g Q₂)
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    apply hne
    have h1 := mem_coe.mp hQ₁
    have h2 := mem_coe.mp hQ₂
    have hu (Q : Finset ℝ²) (hQ : Q ∈ Bad4) (he : e ∈ g Q) : e.2.1 ∪ e.2.2 = Q := by
      simp only [g, dif_pos hQ, mem_insert, mem_singleton] at he
      have hspec := (hex Q hQ).choose_spec.2.choose_spec.choose_spec
      rcases he with rfl | rfl
      · exact hspec.2
      · rw [union_comm]; exact hspec.2
    exact (hu Q₁ h1 he₁).symm.trans (hu Q₂ h2 he₂)
  have hle : (Bad4.biUnion g).card ≤ E_all.card := card_le_card hg_sub
  rw [card_biUnion hg_disj, sum_congr rfl hg_card, sum_const, smul_eq_mul, mul_comm,
    card_sigma] at hle
  exact hle

-- Universal bipartite chord-deficit bound

private lemma circumcenter_sign_scalar
    (ux uy vx vy zx zy ox oy r : ℝ)
    (hu : (ux - ox) ^ 2 + (uy - oy) ^ 2 = r ^ 2)
    (hv : (vx - ox) ^ 2 + (vy - oy) ^ 2 = r ^ 2)
    (hz : (zx - ox) ^ 2 + (zy - oy) ^ 2 = r ^ 2) :
    let dx := vx - ux
    let dy := vy - uy
    let d2 := dx ^ 2 + dy ^ 2
    let mx := (ux + vx) / 2
    let my := (uy + vy) / 2
    let cr := dx * (zy - uy) - dy * (zx - ux)
    let dt := (zx - ux) * (zx - vx) + (zy - uy) * (zy - vy)
    let s := dx * (oy - my) - dy * (ox - mx)
    d2 * (ox - mx) = -dy * s ∧
    d2 * (oy - my) = dx * s ∧
    d2 * (4 * r ^ 2 - d2) = 4 * s ^ 2 ∧
    2 * s * cr = d2 * dt := by
  dsimp only
  have hperp : (vx - ux) * (ox - (ux + vx) / 2) + (vy - uy) * (oy - (uy + vy) / 2) = 0 := by
    linear_combination (hu - hv) / 2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (vx - ux) * hperp
  · linear_combination (vy - uy) * hperp
  · linear_combination -2 * ((vx - ux) ^ 2 + (vy - uy) ^ 2) * (hu + hv)
      + 4 * ((vx - ux) * (ox - (ux + vx) / 2) + (vy - uy) * (oy - (uy + vy) / 2)) * hperp
  · linear_combination -((vx - ux) ^ 2 + (vy - uy) ^ 2) * (hz - (hu + hv) / 2)
      - 2 * ((vx - ux) * (zx - (ux + vx) / 2) + (vy - uy) * (zy - (uy + vy) / 2)) * hperp

private lemma equal_radius_opp_sig_scalar
    (d2 cr1 dt1 cr2 dt2 s1 s2 : ℝ)
    (hd2 : 0 < d2) (hsq : 4 * s1 ^ 2 = 4 * s2 ^ 2) (hsne : s1 ≠ s2)
    (hcr1 : cr1 ≠ 0) (hcr2 : cr2 ≠ 0)
    (heq1 : 2 * s1 * cr1 = d2 * dt1) (heq2 : 2 * s2 * cr2 = d2 * dt2) :
    (cr1 * dt1) * (cr2 * dt2) < 0 := by
  have hs_neg : s2 = -s1 := by
    have : (s1 - s2) * (s1 + s2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact False.elim (hsne (by linarith))
    · linarith
  have hs1_ne : s1 ≠ 0 := fun h => hsne (by linarith)
  have hprod : d2 ^ 2 * ((cr1 * dt1) * (cr2 * dt2)) = -4 * s1 ^ 2 * cr1 ^ 2 * cr2 ^ 2 := by
    have e1 : d2 * (cr1 * dt1) = 2 * s1 * cr1 ^ 2 := by
      calc d2 * (cr1 * dt1) = cr1 * (d2 * dt1) := by ring
        _ = cr1 * (2 * s1 * cr1) := by rw [← heq1]
        _ = 2 * s1 * cr1 ^ 2 := by ring
    have e2 : d2 * (cr2 * dt2) = -2 * s1 * cr2 ^ 2 := by
      calc d2 * (cr2 * dt2) = cr2 * (d2 * dt2) := by ring
        _ = cr2 * (2 * s2 * cr2) := by rw [← heq2]
        _ = -2 * s1 * cr2 ^ 2 := by rw [hs_neg]; ring
    calc d2 ^ 2 * ((cr1 * dt1) * (cr2 * dt2))
        = (d2 * (cr1 * dt1)) * (d2 * (cr2 * dt2)) := by ring
      _ = (2 * s1 * cr1 ^ 2) * (-2 * s1 * cr2 ^ 2) := by rw [e1, e2]
      _ = -4 * s1 ^ 2 * cr1 ^ 2 * cr2 ^ 2 := by ring
  have h1 : 0 < s1 ^ 2 := sq_pos_of_ne_zero hs1_ne
  have h2 : 0 < cr1 ^ 2 := sq_pos_of_ne_zero hcr1
  have h3 : 0 < cr2 ^ 2 := sq_pos_of_ne_zero hcr2
  have hrhs_neg : -4 * s1 ^ 2 * cr1 ^ 2 * cr2 ^ 2 < 0 := by
    nlinarith [mul_pos (mul_pos h1 h2) h3]
  have hd2_sq_pos : 0 < d2 ^ 2 := sq_pos_of_ne_zero (ne_of_gt hd2)
  nlinarith

private lemma neg_of_mul_neg_of_pos {a b : ℝ} (h : a * b < 0) (ha : 0 < a) : b < 0 := by nlinarith

private lemma pos_of_mul_neg_of_neg {a b : ℝ} (h : a * b < 0) (ha : a < 0) : 0 < b := by nlinarith

private lemma sq_add_sq_pos_of_ne {x y x' y' : ℝ} (h : x ≠ x' ∨ y ≠ y') :
    0 < (x' - x) ^ 2 + (y' - y) ^ 2 := by
  rcases h with hx | hy
  · have : 0 < (x' - x) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx.symm)
    have : 0 ≤ (y' - y) ^ 2 := sq_nonneg _
    linarith
  · have : 0 < (y' - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hy.symm)
    have : 0 ≤ (x' - x) ^ 2 := sq_nonneg _
    linarith

private lemma equal_radius_opp_sig {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v z₁ z₂ : ℝ²} (hu : u ∈ X) (hv : v ∈ X) (hz₁ : z₁ ∈ X) (hz₂ : z₂ ∈ X)
    (huv : u ≠ v) (huz₁ : u ≠ z₁) (hvz₁ : v ≠ z₁)
    (huz₂ : u ≠ z₂) (hvz₂ : v ≠ z₂) (hz12 : z₁ ≠ z₂) {r : ℝ}
    (hr₁ : OnCircleOfRadius {u, v, z₁} r) (hr₂ : OnCircleOfRadius {u, v, z₂} r) :
    (((v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0)) *
      ((z₁ 0 - u 0) * (z₁ 0 - v 0) + (z₁ 1 - u 1) * (z₁ 1 - v 1))) *
    (((v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0)) *
      ((z₂ 0 - u 0) * (z₂ 0 - v 0) + (z₂ 1 - u 1) * (z₂ 1 - v 1))) < 0 := by
  obtain ⟨o₁, ho₁⟩ := hr₁
  obtain ⟨o₂, ho₂⟩ := hr₂
  have hsq {p o : ℝ²} (h : dist p o = r) : (p 0 - o 0) ^ 2 + (p 1 - o 1) ^ 2 = r ^ 2 := by
    rw [← dist_sq_two, h]
  have sc1 := circumcenter_sign_scalar (u 0) (u 1) (v 0) (v 1) (z₁ 0) (z₁ 1) (o₁ 0) (o₁ 1) r
    (hsq (ho₁ u (by simp))) (hsq (ho₁ v (by simp))) (hsq (ho₁ z₁ (by simp)))
  have sc2 := circumcenter_sign_scalar (u 0) (u 1) (v 0) (v 1) (z₂ 0) (z₂ 1) (o₂ 0) (o₂ 1) r
    (hsq (ho₂ u (by simp))) (hsq (ho₂ v (by simp))) (hsq (ho₂ z₂ (by simp)))
  dsimp only at sc1 sc2
  have hd2_pos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
    apply sq_add_sq_pos_of_ne
    by_contra h
    push Not at h
    apply huv
    ext i; fin_cases i; exact h.1; exact h.2
  have hs_ne : (v 0 - u 0) * (o₁ 1 - (u 1 + v 1) / 2) - (v 1 - u 1) * (o₁ 0 - (u 0 + v 0) / 2) ≠
      (v 0 - u 0) * (o₂ 1 - (u 1 + v 1) / 2) - (v 1 - u 1) * (o₂ 0 - (u 0 + v 0) / 2) := by
    intro heq
    have ho0 : o₁ 0 = o₂ 0 := by
      have h : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (o₁ 0 - (u 0 + v 0) / 2) =
          ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (o₂ 0 - (u 0 + v 0) / 2) := by
        rw [sc1.1, sc2.1, heq]
      have h' := mul_left_cancel₀ (ne_of_gt hd2_pos) h
      linarith
    have ho1 : o₁ 1 = o₂ 1 := by
      have h : ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (o₁ 1 - (u 1 + v 1) / 2) =
          ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2) * (o₂ 1 - (u 1 + v 1) / 2) := by
        rw [sc1.2.1, sc2.2.1, heq]
      have h' := mul_left_cancel₀ (ne_of_gt hd2_pos) h
      linarith
    have hoo : o₁ = o₂ := by ext i; fin_cases i; exact ho0; exact ho1
    exact four_not_on_one gp
      (insert_subset hu (insert_subset hv (insert_subset hz₁ (singleton_subset_iff.mpr hz₂))))
      huv huz₁ huz₂ hvz₁ hvz₂ hz12 o₁ r
      (ho₁ u (by simp)) (ho₁ v (by simp)) (ho₁ z₁ (by simp)) (hoo ▸ ho₂ z₂ (by simp))
  exact equal_radius_opp_sig_scalar
    ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2)
    ((v 0 - u 0) * (z₁ 1 - u 1) - (v 1 - u 1) * (z₁ 0 - u 0))
    ((z₁ 0 - u 0) * (z₁ 0 - v 0) + (z₁ 1 - u 1) * (z₁ 1 - v 1))
    ((v 0 - u 0) * (z₂ 1 - u 1) - (v 1 - u 1) * (z₂ 0 - u 0))
    ((z₂ 0 - u 0) * (z₂ 0 - v 0) + (z₂ 1 - u 1) * (z₂ 1 - v 1))
    ((v 0 - u 0) * (o₁ 1 - (u 1 + v 1) / 2) - (v 1 - u 1) * (o₁ 0 - (u 0 + v 0) / 2))
    ((v 0 - u 0) * (o₂ 1 - (u 1 + v 1) / 2) - (v 1 - u 1) * (o₂ 0 - (u 0 + v 0) / 2))
    hd2_pos (sc1.2.2.1.symm.trans sc2.2.2.1) hs_ne
    (det_ne_zero gp hu hv hz₁ huv huz₁ hvz₁)
    (det_ne_zero gp hu hv hz₂ huv huz₂ hvz₂)
    sc1.2.2.2 sc2.2.2.2

lemma adj_le_two_min_sig {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {u v : ℝ²} (hu : u ∈ X) (hv : v ∈ X.erase u) :
    let sig (z : ℝ²) := ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
      ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1))
    ((((X.powersetCard 3).filter (({u, v} : Finset ℝ²) ⊆ ·)) ×ˢ
      ((X.powersetCard 3).filter (({u, v} : Finset ℝ²) ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card ≤
    2 * min (((X \ {u, v}).filter (fun z => 0 < sig z)).card)
            (((X \ {u, v}).filter (fun z => sig z < 0)).card) := by
  dsimp only
  have hvX : v ∈ X := (mem_erase.mp hv).2
  have huv : u ≠ v := (mem_erase.mp hv).1.symm
  let E : Finset ℝ² := {u, v}
  have hEX : E ⊆ X := insert_subset hu (singleton_subset_iff.mpr hvX)
  have hEc : E.card = 2 := card_pair huv
  let sig (z : ℝ²) := ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
    ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1))
  let S := (X.powersetCard 3).filter (E ⊆ ·)
  let Q := (S ×ˢ S).filter (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)
  let R := ((X \ E) ×ˢ (X \ E)).filter (fun p => p.2 ≠ p.1 ∧
    ∃ r, OnCircleOfRadius (insert p.1 E) r ∧ OnCircleOfRadius (insert p.2 E) r)
  have hRQ : R.card = Q.card := by
    apply card_bij (fun (p : ℝ² × ℝ²) _ => (insert p.1 E, insert p.2 E))
    · intro p hp
      obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := mem_product.mp hmem
      obtain ⟨h1X, h1E⟩ := mem_sdiff.mp hp1
      obtain ⟨h2X, h2E⟩ := mem_sdiff.mp hp2
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h1X hEX,
          by rw [card_insert_of_notMem h1E, hEc]⟩, subset_insert ..⟩,
         mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset h2X hEX,
          by rw [card_insert_of_notMem h2E, hEc]⟩, subset_insert ..⟩⟩,
        fun heq => hne ?_, r, hr1, hr2⟩
      have heq' : insert p.2 E = insert p.1 E := heq
      have hmem2 : p.2 ∈ insert p.1 E := heq' ▸ mem_insert_self p.2 E
      exact (mem_insert.mp hmem2).resolve_right h2E
    · intro p hp q _ heq
      have h1 : insert p.1 E = insert q.1 E := congrArg Prod.fst heq
      have h2 : insert p.2 E = insert q.2 E := congrArg Prod.snd heq
      have hp1 := mem_sdiff.mp (mem_product.mp (mem_filter.mp hp).1).1
      have hp2 := mem_sdiff.mp (mem_product.mp (mem_filter.mp hp).1).2
      have e1 : p.1 = q.1 := (mem_insert.mp (h1 ▸ mem_insert_self p.1 E)).resolve_right hp1.2
      have e2 : p.2 = q.2 := (mem_insert.mp (h2 ▸ mem_insert_self p.2 E)).resolve_right hp2.2
      exact Prod.ext e1 e2
    · intro x hx
      obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hx
      have extr {T : Finset ℝ²} (hT : T ∈ S) : ∃ z ∈ X \ E, insert z E = T := by
        obtain ⟨hT3, hET⟩ := mem_filter.mp hT
        obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
        have h1 : (T \ E).card = 1 := by rw [card_sdiff_of_subset hET, hTc, hEc]
        obtain ⟨z, hz⟩ := card_eq_one.mp h1
        have hzTE : z ∈ T \ E := by rw [hz]; simp
        refine ⟨z, mem_sdiff.mpr ⟨hTX (mem_sdiff.mp hzTE).1, (mem_sdiff.mp hzTE).2⟩, ?_⟩
        ext w; simp only [mem_insert]
        constructor
        · rintro (rfl | hw)
          · exact (mem_sdiff.mp hzTE).1
          · exact hET hw
        · intro hw
          by_cases hwE : w ∈ E
          · exact Or.inr hwE
          · have : w ∈ T \ E := mem_sdiff.mpr ⟨hw, hwE⟩
            rw [hz] at this; exact Or.inl (mem_singleton.mp this)
      obtain ⟨z1, hz1, hz1e⟩ := extr (mem_product.mp hmem).1
      obtain ⟨z2, hz2, hz2e⟩ := extr (mem_product.mp hmem).2
      refine ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨hz1, hz2⟩,
        fun h => hne (by change z2 = z1 at h; rw [← hz1e, ← hz2e, h]),
        r, hz1e.symm ▸ hr1, hz2e.symm ▸ hr2⟩, Prod.ext hz1e hz2e⟩
  have hopp {p : ℝ² × ℝ²} (hp : p ∈ R) : sig p.1 * sig p.2 < 0 := by
    obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hp
    obtain ⟨h1X, h1E⟩ := mem_sdiff.mp (mem_product.mp hmem).1
    obtain ⟨h2X, h2E⟩ := mem_sdiff.mp (mem_product.mp hmem).2
    have h1u : u ≠ p.1 := fun h => h1E (by simp [E, h])
    have h1v : v ≠ p.1 := fun h => h1E (by simp [E, h])
    have h2u : u ≠ p.2 := fun h => h2E (by simp [E, h])
    have h2v : v ≠ p.2 := fun h => h2E (by simp [E, h])
    have eq1 : ({u, v, p.1} : Finset ℝ²) = insert p.1 E := by ext t; simp [E]; tauto
    have eq2 : ({u, v, p.2} : Finset ℝ²) = insert p.2 E := by ext t; simp [E]; tauto
    exact equal_radius_opp_sig gp hu hvX h1X h2X huv h1u h1v h2u h2v hne.symm
      (eq1 ▸ hr1) (eq2 ▸ hr2)
  let A := (X \ E).filter (fun z => 0 < sig z)
  let B := (X \ E).filter (fun z => sig z < 0)
  let RA := R.filter (fun p => 0 < sig p.1)
  let RB := R.filter (fun p => sig p.1 < 0)
  have hR_split : R = RA ∪ RB := by
    ext p; simp only [RA, RB, mem_union, mem_filter]
    constructor
    · intro hp
      have hlt := hopp hp
      rcases lt_trichotomy (sig p.1) 0 with h | h | h
      · exact Or.inr ⟨hp, h⟩
      · rw [h, zero_mul] at hlt; exact False.elim (lt_irrefl 0 hlt)
      · exact Or.inl ⟨hp, h⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hdisj : Disjoint RA RB := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have ha := (mem_filter.mp h1).2
    have hb := (mem_filter.mp h2).2
    linarith
  have hRA_eq_RB : RA.card = RB.card := by
    apply card_bij (fun (p : ℝ² × ℝ²) _ => (p.2, p.1))
    · intro p hp
      obtain ⟨hpR, hpos⟩ := mem_filter.mp hp
      have hneg : sig p.2 < 0 := neg_of_mul_neg_of_pos (hopp hpR) hpos
      obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hpR
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, r, hr2, hr1⟩, hneg⟩
    · intro p _ q _ heq
      exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
    · intro p hp
      obtain ⟨hpR, hneg⟩ := mem_filter.mp hp
      have hpos : 0 < sig p.2 := pos_of_mul_neg_of_neg (hopp hpR) hneg
      obtain ⟨hmem, hne, r, hr1, hr2⟩ := mem_filter.mp hpR
      obtain ⟨h1, h2⟩ := mem_product.mp hmem
      exact ⟨(p.2, p.1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h2, h1⟩, hne.symm, r, hr2, hr1⟩, hpos⟩, rfl⟩
  have hRA_le_A : RA.card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      obtain ⟨hpR, hpos⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpR).1).1, hpos⟩
    · intro p hp q hq hfst
      have hpR := (mem_filter.mp (mem_coe.mp hp)).1
      have hqR := (mem_filter.mp (mem_coe.mp hq)).1
      change p.1 = q.1 at hfst
      by_contra hne
      have h2ne : p.2 ≠ q.2 := fun h => hne (Prod.ext hfst h)
      obtain ⟨hpm, hpne, r1, hr1a, hr1b⟩ := mem_filter.mp hpR
      obtain ⟨hqm, hqne, r2, hr2a, hr2b⟩ := mem_filter.mp hqR
      have hp1 := mem_sdiff.mp (mem_product.mp hpm).1
      have hp2 := mem_sdiff.mp (mem_product.mp hpm).2
      have hq2 := mem_sdiff.mp (mem_product.mp hqm).2
      have hrr : r1 = r2 := radius_unique_at_insert hEc hp1.2 hr1a (hfst ▸ hr2a)
      subst r2
      exact three_insert_impossible gp.2 hEX hEc hp1.1 hp2.1 hq2.1 hp1.2 hp2.2 hq2.2
        hpne.symm (hfst ▸ hqne.symm) h2ne hr1a hr1b hr2b
  have hRA_le_B : RA.card ≤ B.card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      obtain ⟨hpR, hpos⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hpR).1).2,
        neg_of_mul_neg_of_pos (hopp hpR) hpos⟩
    · intro p hp q hq hsnd
      have hpR := (mem_filter.mp (mem_coe.mp hp)).1
      have hqR := (mem_filter.mp (mem_coe.mp hq)).1
      change p.2 = q.2 at hsnd
      by_contra hne
      have h1ne : p.1 ≠ q.1 := fun h => hne (Prod.ext h hsnd)
      obtain ⟨hpm, hpne, r1, hr1a, hr1b⟩ := mem_filter.mp hpR
      obtain ⟨hqm, hqne, r2, hr2a, hr2b⟩ := mem_filter.mp hqR
      have hp1 := mem_sdiff.mp (mem_product.mp hpm).1
      have hp2 := mem_sdiff.mp (mem_product.mp hpm).2
      have hq1 := mem_sdiff.mp (mem_product.mp hqm).1
      have hrr : r1 = r2 := radius_unique_at_insert hEc hp2.2 hr1b (hsnd ▸ hr2b)
      subst r2
      exact three_insert_impossible gp.2 hEX hEc hp2.1 hp1.1 hq1.1 hp2.2 hp1.2 hq1.2
        hpne (hsnd ▸ hqne) h1ne hr1b hr1a hr2a
  have hRc : R.card = 2 * RA.card := by
    rw [hR_split, card_union_of_disjoint hdisj, hRA_eq_RB]; omega
  change Q.card ≤ 2 * min A.card B.card
  rw [← hRQ, hRc]
  omega

-- 3-edge fan path / parallelogram theorem

private lemma fan_path3_u {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {b₁ b₂ b₃ b₄ v : ℝ²}
    (hb₁ : b₁ ∈ X) (hb₂ : b₂ ∈ X) (hb₃ : b₃ ∈ X) (hb₄ : b₄ ∈ X)
    (h4 : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4)
    (hv : v ∈ X \ {b₁, b₂, b₃, b₄}) {r : ℝ}
    (h12 : OnCircleOfRadius {v, b₁, b₂} r)
    (h23 : OnCircleOfRadius {v, b₂, b₃} r)
    (h34 : OnCircleOfRadius {v, b₃, b₄} r) :
    ∃ o₂ : ℝ²,
      dist v o₂ = r ∧ dist b₂ o₂ = r ∧ dist b₃ o₂ = r ∧
      dist (o₂ - v) 0 = r ∧ dist (o₂ - v) (b₂ - b₁) = r ∧ dist (o₂ - v) (b₃ - b₄) = r := by
  obtain ⟨h12n, h13n, h14n, h23n, h24n, h34n⟩ := distinct4 h4
  obtain ⟨hvX, hvB⟩ := mem_sdiff.mp hv
  have hv1 : v ≠ b₁ := fun h => hvB (by simp [h])
  have hv2 : v ≠ b₂ := fun h => hvB (by simp [h])
  have hv3 : v ≠ b₃ := fun h => hvB (by simp [h])
  have hv4 : v ≠ b₄ := fun h => hvB (by simp [h])
  obtain ⟨o₁, ho₁⟩ := h12
  obtain ⟨o₂, ho₂⟩ := h23
  obtain ⟨o₃, ho₃⟩ := h34
  have ho12 : o₁ ≠ o₂ := fun heq =>
    four_not_on_one gp
      (insert_subset hvX (insert_subset hb₁ (insert_subset hb₂ (singleton_subset_iff.mpr hb₃))))
      hv1 hv2 hv3 h12n h13n h23n o₁ r
      (ho₁ v (by simp)) (ho₁ b₁ (by simp)) (ho₁ b₂ (by simp)) (heq ▸ ho₂ b₃ (by simp))
  have ho23 : o₂ ≠ o₃ := fun heq =>
    four_not_on_one gp
      (insert_subset hvX (insert_subset hb₂ (insert_subset hb₃ (singleton_subset_iff.mpr hb₄))))
      hv2 hv3 hv4 h23n h24n h34n o₂ r
      (ho₂ v (by simp)) (ho₂ b₂ (by simp)) (ho₂ b₃ (by simp)) (heq ▸ ho₃ b₄ (by simp))
  have hsum12 : v + b₂ = o₁ + o₂ :=
    chord_sum hv2 ho12 (ho₁ v (by simp)) (ho₂ v (by simp)) (ho₁ b₂ (by simp)) (ho₂ b₂ (by simp))
  have hsum23 : v + b₃ = o₂ + o₃ :=
    chord_sum hv3 ho23 (ho₂ v (by simp)) (ho₃ v (by simp)) (ho₂ b₃ (by simp)) (ho₃ b₃ (by simp))
  have ho1_eq : o₁ = v + b₂ - o₂ := by rw [hsum12]; abel
  have ho3_eq : o₃ = v + b₃ - o₂ := by rw [hsum23]; abel
  refine ⟨o₂, ho₂ v (by simp), ho₂ b₂ (by simp), ho₂ b₃ (by simp), ?_, ?_, ?_⟩
  · rw [dist_zero_right, ← dist_eq_norm, dist_comm]; exact ho₂ v (by simp)
  · have h1 := ho₁ b₁ (by simp)
    rw [ho1_eq, dist_eq_norm] at h1
    rw [dist_eq_norm]
    convert h1 using 1
    congr 1; abel
  · have h3 := ho₃ b₄ (by simp)
    rw [ho3_eq, dist_eq_norm] at h3
    rw [dist_eq_norm]
    convert h3 using 1
    congr 1; abel

lemma fan_path3_dichotomy {X : Finset ℝ²} (gp : InGeneralPosition (X : Set ℝ²))
    {b₁ b₂ b₃ b₄ : ℝ²} (hb₁ : b₁ ∈ X) (hb₂ : b₂ ∈ X) (hb₃ : b₃ ∈ X) (hb₄ : b₄ ∈ X)
    (h4 : ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4) :
    (b₁ + b₃ = b₂ + b₄ ∧ ∀ v ∈ X \ {b₁, b₂, b₃, b₄}, ∀ t,
      OnCircleOfRadius {v, b₁, b₂} t → OnCircleOfRadius {v, b₂, b₃} t →
      OnCircleOfRadius {v, b₃, b₄} t → OnCircleOfRadius {v, b₄, b₁} t) ∨
    (b₁ + b₃ ≠ b₂ + b₄ ∧ ((X \ {b₁, b₂, b₃, b₄}).filter (fun v => ∃ t,
      OnCircleOfRadius {v, b₁, b₂} t ∧ OnCircleOfRadius {v, b₂, b₃} t ∧
      OnCircleOfRadius {v, b₃, b₄} t)).card ≤ 2) := by
  obtain ⟨h12n, _, _, h23n, _, h34n⟩ := distinct4 h4
  by_cases hpar : b₁ + b₃ = b₂ + b₄
  · left
    refine ⟨hpar, fun v hv t h12 h23 h34 => ?_⟩
    obtain ⟨o₂, _, hbo2, hco2, _, hu12, _⟩ := fan_path3_u gp hb₁ hb₂ hb₃ hb₄ h4 hv h12 h23 h34
    refine ⟨o₂ - (b₂ - b₁), fun x hx => ?_⟩
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx <;> subst x
    · rw [dist_eq_norm] at hu12 ⊢
      convert hu12 using 1
      rw [← norm_neg]; congr 1; abel
    · rw [dist_eq_norm] at hco2 ⊢
      convert hco2 using 1
      congr 1
      have h3 : b₄ + b₂ - b₁ = b₃ := by rw [add_comm b₄ b₂, ← hpar]; abel
      calc b₄ - (o₂ - (b₂ - b₁)) = (b₄ + b₂ - b₁) - o₂ := by abel
        _ = b₃ - o₂ := by rw [h3]
    · rw [dist_eq_norm] at hbo2 ⊢
      convert hbo2 using 1
      congr 1; abel
  · right
    refine ⟨hpar, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨v₁, v₂, v₃, hv₁, hv₂, hv₃, hv12, hv13, hv23⟩ := two_lt_card_iff.mp hlt
    obtain ⟨hv₁m, r₁, h1a, h1b, h1c⟩ := mem_filter.mp hv₁
    obtain ⟨hv₂m, r₂, h2a, h2b, h2c⟩ := mem_filter.mp hv₂
    obtain ⟨hv₃m, r₃, h3a, h3b, h3c⟩ := mem_filter.mp hv₃
    obtain ⟨o₁, _, hb1, hc1, hu10, hu11, hu12⟩ := fan_path3_u gp hb₁ hb₂ hb₃ hb₄ h4 hv₁m h1a h1b h1c
    obtain ⟨o₂, _, hb2, hc2, hu20, hu21, hu22⟩ := fan_path3_u gp hb₁ hb₂ hb₃ hb₄ h4 hv₂m h2a h2b h2c
    obtain ⟨o₃, _, hb3, hc3, hu30, hu31, hu32⟩ := fan_path3_u gp hb₁ hb₂ hb₃ hb₄ h4 hv₃m h3a h3b h3c
    have h0ne : (0 : ℝ²) ≠ b₂ - b₁ := fun h => h12n (sub_eq_zero.mp h.symm).symm
    have huniq {u u' : ℝ²} {r r' : ℝ}
        (h0 : dist u 0 = r) (h1 : dist u (b₂ - b₁) = r) (h2 : dist u (b₃ - b₄) = r)
        (h0' : dist u' 0 = r') (h1' : dist u' (b₂ - b₁) = r') (h2' : dist u' (b₃ - b₄) = r') :
        u = u' ∧ r = r' := by
      have huu : u = u' := by
        by_contra hne
        rcases two_distances hne h0ne
          ((dist_comm _ _).trans h0) ((dist_comm _ _).trans h1) ((dist_comm _ _).trans h2)
          ((dist_comm _ _).trans h0') ((dist_comm _ _).trans h1') ((dist_comm _ _).trans h2')
          with h | h
        · exact h34n (sub_eq_zero.mp h)
        · apply hpar
          calc b₁ + b₃ = b₁ + (b₄ + (b₃ - b₄)) := by abel
            _ = b₁ + (b₄ + (b₂ - b₁)) := by rw [h]
            _ = b₂ + b₄ := by abel
      exact ⟨huu, by rw [← h0, huu, h0']⟩
    obtain ⟨hu12_eq, hr12_eq⟩ := huniq hu10 hu11 hu12 hu20 hu21 hu22
    obtain ⟨hu13_eq, hr13_eq⟩ := huniq hu10 hu11 hu12 hu30 hu31 hu32
    have ho12 : o₁ ≠ o₂ := fun h => hv12 (by
      have hsub := congrArg (fun x => x - (o₁ - v₁)) h
      have e1 : o₁ - (o₁ - v₁) = v₁ := by abel
      have e2 : o₂ - (o₁ - v₁) = v₂ := by rw [hu12_eq]; abel
      exact e1.symm.trans (hsub.trans e2))
    have ho13 : o₁ ≠ o₃ := fun h => hv13 (by
      have hsub := congrArg (fun x => x - (o₁ - v₁)) h
      have e1 : o₁ - (o₁ - v₁) = v₁ := by abel
      have e2 : o₃ - (o₁ - v₁) = v₃ := by rw [hu13_eq]; abel
      exact e1.symm.trans (hsub.trans e2))
    have ho23 : o₂ ≠ o₃ := fun h => hv23 (by
      have hsub := congrArg (fun x => x - (o₂ - v₂)) h
      have e1 : o₂ - (o₂ - v₂) = v₂ := by abel
      have e2 : o₃ - (o₂ - v₂) = v₃ := by rw [← hu12_eq, hu13_eq]; abel
      exact e1.symm.trans (hsub.trans e2))
    rcases two_distances h23n ho12
      ((dist_comm _ _).trans hb1) ((dist_comm _ _).trans (hr12_eq ▸ hb2))
      ((dist_comm _ _).trans (hr13_eq ▸ hb3))
      ((dist_comm _ _).trans hc1) ((dist_comm _ _).trans (hr12_eq ▸ hc2))
      ((dist_comm _ _).trans (hr13_eq ▸ hc3)) with h | h
    · exact ho13 h.symm
    · exact ho23 h.symm


lemma fan_card_le_36 {X : Finset ℝ²} (hX : X.card = 37) (gp : InGeneralPosition (X : Set ℝ²))
    {u : ℝ²} (hu : u ∈ X) (r : ℝ) :
    (((X.erase u).powersetCard 2).filter (fun P => OnCircleOfRadius (insert u P) r)).card ≤ 36 := by
  let F := ((X.erase u).powersetCard 2).filter (fun P => OnCircleOfRadius (insert u P) r)
  have hsum1 : ∑ P ∈ F, P.card = 2 * F.card := by
    rw [sum_congr rfl (fun P hP => (mem_powersetCard.mp (mem_filter.mp hP).1).2),
      sum_const, smul_eq_mul, mul_comm]
  have hsum2 : ∑ P ∈ F, P.card = ∑ x ∈ X.erase u, (F.filter (x ∈ ·)).card := by
    have h1 : ∀ P ∈ F, P.card = ∑ x ∈ X.erase u, if x ∈ P then 1 else 0 := by
      intro P hP
      have hsub := (mem_powersetCard.mp (mem_filter.mp hP).1).1
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]
    rw [sum_congr rfl h1, sum_comm]
    exact sum_congr rfl fun x _ => by rw [← card_filter]
  have hsum3 : ∑ x ∈ X.erase u, (F.filter (x ∈ ·)).card ≤ ∑ _x ∈ X.erase u, 2 :=
    sum_le_sum fun x _ => fan_degree gp hu r x
  have her : (X.erase u).card = 36 := by rw [card_erase_of_mem hu, hX]
  simp only [sum_const, smul_eq_mul, her] at hsum3
  change F.card ≤ 36
  omega

lemma two_dense_radii_of_E1 {X : Finset ℝ²} (hX : X.card = 37)
    (gp : InGeneralPosition (X : Set ℝ²)) (c : Finset ℝ² → ℝ)
    (track : ∀ T ⊆ X, T.card = 3 → ∀ r : ℝ, c T = r ↔ OnCircleOfRadius T r)
    (hE1 : 288600 ≤ ∑ u ∈ X, ∑ g ∈ (X.powersetCard 3).filter (u ∈ ·),
      ((((X.powersetCard 3).filter (u ∈ ·)).filter (fun q => c q = c g)).card - 1)) :
    ∃ u ∈ X, ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧
      13 ≤ (((X.erase u).powersetCard 2).filter (fun P => OnCircleOfRadius (insert u P) r₁)).card ∧
      13 ≤ (((X.erase u).powersetCard 2).filter (fun P => OnCircleOfRadius (insert u P) r₂)).card := by
  by_contra hno
  push Not at hno
  let Ga (u : ℝ²) := (X.powersetCard 3).filter (u ∈ ·)
  let F (u : ℝ²) (r : ℝ) := ((X.erase u).powersetCard 2).filter (fun P => OnCircleOfRadius (insert u P) r)
  have hGa_card (u : ℝ²) (hu : u ∈ X) : (Ga u).card = 630 := by
    have hbij : ((X.erase u).powersetCard 2).card = (Ga u).card := by
      apply card_bij (fun (P : Finset ℝ²) _ => insert u P)
      · intro P hP
        obtain ⟨hsub, hPc⟩ := mem_powersetCard.mp hP
        have huP : u ∉ P := fun h => (mem_erase.mp (hsub h)).1 rfl
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hu (hsub.trans (erase_subset ..)),
          by rw [card_insert_of_notMem huP, hPc]⟩, mem_insert_self ..⟩
      · intro P₁ hP₁ P₂ hP₂ heq
        have hu1 : u ∉ P₁ := fun h => (mem_erase.mp ((mem_powersetCard.mp hP₁).1 h)).1 rfl
        have hu2 : u ∉ P₂ := fun h => (mem_erase.mp ((mem_powersetCard.mp hP₂).1 h)).1 rfl
        have := congrArg (fun S : Finset ℝ² => S.erase u) heq
        simpa only [erase_insert hu1, erase_insert hu2] using this
      · intro T hT
        obtain ⟨hT3, huT⟩ := mem_filter.mp hT
        obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
        refine ⟨T.erase u, mem_powersetCard.mpr ⟨erase_subset_erase u hTX,
          by rw [card_erase_of_mem huT, hTc]⟩, insert_erase huT⟩
    rw [← hbij, card_powersetCard, card_erase_of_mem hu, hX]; decide
  have hfiber_eq (u : ℝ²) (hu : u ∈ X) (r : ℝ) :
      ((Ga u).filter (fun q => c q = r)).card = (F u r).card := by
    symm
    apply card_bij (fun (P : Finset ℝ²) _ => insert u P)
    · intro P hP
      obtain ⟨hP2, hPr⟩ := mem_filter.mp hP
      obtain ⟨hsub, hPc⟩ := mem_powersetCard.mp hP2
      have huP : u ∉ P := fun h => (mem_erase.mp (hsub h)).1 rfl
      have hsubX : insert u P ⊆ X := insert_subset hu (hsub.trans (erase_subset ..))
      have hc3 : (insert u P).card = 3 := by rw [card_insert_of_notMem huP, hPc]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hsubX, hc3⟩, mem_insert_self ..⟩,
        (track _ hsubX hc3 r).mpr hPr⟩
    · intro P₁ hP₁ P₂ hP₂ heq
      have hu1 : u ∉ P₁ := fun h => (mem_erase.mp ((mem_powersetCard.mp (mem_filter.mp hP₁).1).1 h)).1 rfl
      have hu2 : u ∉ P₂ := fun h => (mem_erase.mp ((mem_powersetCard.mp (mem_filter.mp hP₂).1).1 h)).1 rfl
      have := congrArg (fun S : Finset ℝ² => S.erase u) heq
      simpa only [erase_insert hu1, erase_insert hu2] using this
    · intro T hT
      obtain ⟨hTGa, hcT⟩ := mem_filter.mp hT
      obtain ⟨hT3, huT⟩ := mem_filter.mp hTGa
      obtain ⟨hTX, hTc⟩ := mem_powersetCard.mp hT3
      refine ⟨T.erase u, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset_erase u hTX,
        by rw [card_erase_of_mem huT, hTc]⟩, ?_⟩, insert_erase huT⟩
      rw [insert_erase huT]
      exact (track T hTX hTc r).mp hcT
  have hper_u (u : ℝ²) (hu : u ∈ X) :
      ∑ g ∈ Ga u, (((Ga u).filter (fun q => c q = c g)).card - 1) ≤ 7794 := by
    by_cases hd : ∃ r₀ : ℝ, 13 ≤ (F u r₀).card
    · obtain ⟨r₀, hr₀⟩ := hd
      have hterm : ∀ g ∈ Ga u,
          (((Ga u).filter (fun q => c q = c g)).card - 1) ≤ 11 + if c g = r₀ then 24 else 0 := by
        intro g _
        rw [hfiber_eq u hu (c g)]
        by_cases hcg : c g = r₀
        · rw [if_pos hcg, hcg]
          have h36 := fan_card_le_36 hX gp hu r₀
          change (F u r₀).card ≤ 36 at h36
          omega
        · rw [if_neg hcg]
          have h12 : (F u (c g)).card < 13 := hno u hu r₀ (c g) (Ne.symm hcg) hr₀
          omega
      have hsum := sum_le_sum hterm
      rw [sum_add_distrib, sum_const, smul_eq_mul, hGa_card u hu] at hsum
      have hite : ∑ g ∈ Ga u, (if c g = r₀ then 24 else 0) = 24 * (F u r₀).card := by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_comm, hfiber_eq u hu r₀]
      rw [hite] at hsum
      have h36 := fan_card_le_36 hX gp hu r₀
      change (F u r₀).card ≤ 36 at h36
      omega
    · push Not at hd
      have hterm : ∀ g ∈ Ga u, (((Ga u).filter (fun q => c q = c g)).card - 1) ≤ 11 := by
        intro g _
        rw [hfiber_eq u hu (c g)]
        have h12 : (F u (c g)).card < 13 := hd (c g)
        omega
      have hsum := sum_le_sum hterm
      rw [sum_const, smul_eq_mul, hGa_card u hu] at hsum
      omega
  have htot := sum_le_sum hper_u
  rw [sum_const, smul_eq_mul, hX] at htot
  change 288600 ≤ ∑ u ∈ X, ∑ g ∈ Ga u, (((Ga u).filter (fun q => c q = c g)).card - 1) at hE1
  omega

lemma Aord_eq_sum_adj {X : Finset ℝ²} (c : Finset ℝ² → ℝ)
    (same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T)) :
    ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
      (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card =
    ∑ P ∈ X.powersetCard 2,
      ((((X.powersetCard 3).filter (P ⊆ ·)) ×ˢ ((X.powersetCard 3).filter (P ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card := by
  let T3 := X.powersetCard 3
  let A_set := (T3 ×ˢ T3).filter
    (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)
  have hpart : A_set = (X.powersetCard 2).biUnion (fun P => A_set.filter (fun x => x.1 ∩ x.2 = P)) := by
    ext x; simp only [mem_biUnion, mem_filter, mem_powersetCard, A_set]
    constructor
    · intro hx
      obtain ⟨hxP, hne, hceq, hi2⟩ := hx
      exact ⟨x.1 ∩ x.2, ⟨inter_subset_left.trans (mem_powersetCard.mp (mem_product.mp hxP).1).1, hi2⟩,
        ⟨hxP, hne, hceq, hi2⟩, rfl⟩
    · rintro ⟨_, _, hx, _⟩; exact hx
  have hdisj : (X.powersetCard 2 : Set (Finset ℝ²)).PairwiseDisjoint
      (fun P => A_set.filter (fun x => x.1 ∩ x.2 = P)) := by
    intro P₁ _ P₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hfiber (P : Finset ℝ²) (hP : P ∈ X.powersetCard 2) :
      A_set.filter (fun x => x.1 ∩ x.2 = P) =
      (((T3.filter (P ⊆ ·)) ×ˢ (T3.filter (P ⊆ ·))).filter
        (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)) := by
    obtain ⟨_, hPc⟩ := mem_powersetCard.mp hP
    ext x; simp only [A_set, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hne, hceq, _⟩, hinter⟩
      refine ⟨⟨⟨h1, hinter ▸ inter_subset_left⟩, ⟨h2, hinter ▸ inter_subset_right⟩⟩,
        hne, (same x.1 h1 x.2 h2).mpr hceq⟩
    · rintro ⟨⟨⟨h1, hP1⟩, ⟨h2, hP2⟩⟩, hne, hr⟩
      have h1c := (mem_powersetCard.mp h1).2
      have h2c := (mem_powersetCard.mp h2).2
      have hsub : P ⊆ x.1 ∩ x.2 := subset_inter hP1 hP2
      have hle : (x.1 ∩ x.2).card ≤ 2 := by
        by_contra hgt
        have h3 : (x.1 ∩ x.2).card = 3 := by
          have := card_le_card (inter_subset_left (s₁ := x.1) (s₂ := x.2)); omega
        have e1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := x.1) (s₂ := x.2)) (by omega)
        have e2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := x.1) (s₂ := x.2)) (by omega)
        exact hne (e2.symm.trans e1)
      have heq : x.1 ∩ x.2 = P := (eq_of_subset_of_card_le hsub (by omega)).symm
      exact ⟨⟨⟨h1, h2⟩, hne, (same x.1 h1 x.2 h2).mp hr, heq ▸ hPc⟩, heq⟩
  change A_set.card = _
  rw [hpart, card_biUnion hdisj]
  exact sum_congr rfl fun P hP => congrArg Finset.card (hfiber P hP)

end OMA.R1H3R1H1R1.Extra


namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1
open Finset EuclideanGeometry Erdos827 Erdos827Fan OMA.R1H3R1H1R1.Count OMA.R1H3R1H1R1.Hyperbola OMA.R1H3R1H1R1.Extra
open scoped Classical

/-- Case 1: some vertex of the monochromatic block `K` has a second dense radius `s != r`, alongside global energy/deficit bounds, bipartite chord-deficit bound, 3-edge fan path dichotomy, and 396 outside pairs. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let T3 := X.powersetCard 3
  let adj (P : Finset ℝ²) := (((T3.filter (P ⊆ ·)) ×ˢ (T3.filter (P ⊆ ·))).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card
  let Def' := ∑ P ∈ X.powersetCard 2, (34 - adj P)
  let E1 := ∑ v ∈ X, ∑ T ∈ T3.filter (v ∈ ·),
    ((T3.filter (fun U => v ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)
  let F (v : ℝ²) (t : ℝ) := ((X.erase v).powersetCard 2).filter (fun P => OnCircleOfRadius (insert v P) t)
  let sig (u v z : ℝ²) := ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
    ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1))
  Def' ≤ 13320 → 288600 ≤ E1 → E1 + 18 * Def' ≤ 803862 →
  (∀ u ∈ X, ∀ v ∈ X.erase u, adj {u, v} ≤ 2 * min
    (((X \ {u, v}).filter (fun z => 0 < sig u v z)).card)
    (((X \ {u, v}).filter (fun z => sig u v z < 0)).card)) →
  (∀ b₁ ∈ X, ∀ b₂ ∈ X, ∀ b₃ ∈ X, ∀ b₄ ∈ X, ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4 →
    (b₁ + b₃ = b₂ + b₄ ∧ ∀ v ∈ X \ {b₁, b₂, b₃, b₄}, ∀ t,
      OnCircleOfRadius {v, b₁, b₂} t → OnCircleOfRadius {v, b₂, b₃} t →
      OnCircleOfRadius {v, b₃, b₄} t → OnCircleOfRadius {v, b₄, b₁} t) ∨
    (b₁ + b₃ ≠ b₂ + b₄ ∧ ((X \ {b₁, b₂, b₃, b₄}).filter (fun v => ∃ t,
      OnCircleOfRadius {v, b₁, b₂} t ∧ OnCircleOfRadius {v, b₂, b₃} t ∧
      OnCircleOfRadius {v, b₃, b₄} t)).card ≤ 2)) →
  ∀ a ∈ X, ∀ r : ℝ, 13 ≤ (F a r).card →
  ∀ K ⊆ X, a ∈ K → K.card = 4 → (∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r) →
  (∀ P ⊆ K, P.card = 2 → ∀ z ∈ X \ K, ¬ OnCircleOfRadius (insert z P) r) →
  396 ≤ (((X \ K).powersetCard 2).filter (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r)).card →
  ∀ M ⊆ F a r, M.card = 4 → (M : Set (Finset ℝ²)).Pairwise Disjoint → (∀ B ∈ M, Disjoint B K) →
  (∃ w ∈ K, ∃ s : ℝ, s ≠ r ∧ 13 ≤ (F w s).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- Case 2: every vertex of `K` has at most 12 triangles at every radius `s != r`, while some external vertex `u in X \ K` has two distinct dense radii, alongside global bounds, bipartite chord-deficit bound, 3-edge fan path dichotomy, and 396 outside pairs. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  let T3 := X.powersetCard 3
  let adj (P : Finset ℝ²) := (((T3.filter (P ⊆ ·)) ×ˢ (T3.filter (P ⊆ ·))).filter
    (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card
  let Def' := ∑ P ∈ X.powersetCard 2, (34 - adj P)
  let E1 := ∑ v ∈ X, ∑ T ∈ T3.filter (v ∈ ·),
    ((T3.filter (fun U => v ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)
  let F (v : ℝ²) (t : ℝ) := ((X.erase v).powersetCard 2).filter (fun P => OnCircleOfRadius (insert v P) t)
  let sig (u v z : ℝ²) := ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
    ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1))
  Def' ≤ 13320 → 288600 ≤ E1 → E1 + 18 * Def' ≤ 803862 →
  (∀ u ∈ X, ∀ v ∈ X.erase u, adj {u, v} ≤ 2 * min
    (((X \ {u, v}).filter (fun z => 0 < sig u v z)).card)
    (((X \ {u, v}).filter (fun z => sig u v z < 0)).card)) →
  (∀ b₁ ∈ X, ∀ b₂ ∈ X, ∀ b₃ ∈ X, ∀ b₄ ∈ X, ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4 →
    (b₁ + b₃ = b₂ + b₄ ∧ ∀ v ∈ X \ {b₁, b₂, b₃, b₄}, ∀ t,
      OnCircleOfRadius {v, b₁, b₂} t → OnCircleOfRadius {v, b₂, b₃} t →
      OnCircleOfRadius {v, b₃, b₄} t → OnCircleOfRadius {v, b₄, b₁} t) ∨
    (b₁ + b₃ ≠ b₂ + b₄ ∧ ((X \ {b₁, b₂, b₃, b₄}).filter (fun v => ∃ t,
      OnCircleOfRadius {v, b₁, b₂} t ∧ OnCircleOfRadius {v, b₂, b₃} t ∧
      OnCircleOfRadius {v, b₃, b₄} t)).card ≤ 2)) →
  ∀ a ∈ X, ∀ r : ℝ, 13 ≤ (F a r).card →
  ∀ K ⊆ X, a ∈ K → K.card = 4 → (∀ T ⊆ K, T.card = 3 → OnCircleOfRadius T r) →
  (∀ P ⊆ K, P.card = 2 → ∀ z ∈ X \ K, ¬ OnCircleOfRadius (insert z P) r) →
  396 ≤ (((X \ K).powersetCard 2).filter (fun P => ∀ w ∈ K, ¬ OnCircleOfRadius (insert w P) r)).card →
  ∀ M ⊆ F a r, M.card = 4 → (M : Set (Finset ℝ²)).Pairwise Disjoint → (∀ B ∈ M, Disjoint B K) →
  (∀ w ∈ K, ∀ s : ℝ, s ≠ r → (F w s).card ≤ 12) →
  (∃ u ∈ X \ K, ∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ 13 ≤ (F u r₁).card ∧ 13 ≤ (F u r₂).card) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1.H1 := by
  intro h1 h2 X size gp a ha r hrich K hKX haK hKc hfaces hsat M hMsub hMc hMdisj hMout
  obtain ⟨c, track, cap⟩ := radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  by_cases rb : ∃ Y ∈ X.powersetCard 5, ∀ p ∈ Y.powersetCard 3, ∀ q ∈ Y.powersetCard 3, p ≠ q → c p ≠ c q
  · obtain ⟨Y, hY, inj⟩ := rb
    obtain ⟨YX, Y5⟩ := mem_powersetCard.mp hY
    refine ⟨Y, YX, Y5, ?_⟩
    intro T ty U uy st su ne s hr hs
    have hneq := inj T (mem_powersetCard.mpr ⟨ty, st⟩) U (mem_powersetCard.mpr ⟨uy, su⟩) ne
    exact hneq (((track T (Subset.trans ty YX) st s).mpr hr).trans
      ((track U (Subset.trans uy YX) su s).mpr hs).symm)
  · obtain ⟨hb1, hb2, _hb3, hb4, hb5, hb6⟩ := count_master X c size cap rb
    dsimp only at hb1 hb2 hb4 hb5 hb6
    have hyp := fan_hyperbola_bound X size gp c track
    dsimp only at hyp
    let Ga (u : ℝ²) := (X.powersetCard 3).filter (u ∈ ·)
    let E1c := ∑ u ∈ X, ∑ g ∈ Ga u, (((Ga u).filter (fun q => c q = c g)).card - 1)
    have hE1c : 288600 ≤ E1c := by
      by_contra hlt
      dsimp only [Ga, E1c] at hb1 hb2 hyp hlt
      rcases hyp with h31 | h33 <;> omega
    have htwo := two_dense_radii_of_E1 size gp c track hE1c
    let T3 := X.powersetCard 3
    let adj (P : Finset ℝ²) := (((T3.filter (P ⊆ ·)) ×ˢ (T3.filter (P ⊆ ·))).filter
      (fun x => x.2 ≠ x.1 ∧ ∃ r, OnCircleOfRadius x.1 r ∧ OnCircleOfRadius x.2 r)).card
    let Def' := ∑ P ∈ X.powersetCard 2, (34 - adj P)
    let E1 := ∑ v ∈ X, ∑ T ∈ T3.filter (v ∈ ·),
      ((T3.filter (fun U => v ∈ U ∧ ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)
    have eq_E1 : E1 = E1c := by
      dsimp only [E1, E1c, Ga, T3]
      apply sum_congr rfl; intro u _
      apply sum_congr rfl; intro T hT
      obtain ⟨hT3, _⟩ := mem_filter.mp hT
      congr 2; ext U; simp only [mem_filter]
      constructor
      · rintro ⟨hU3, huU, hr⟩; exact ⟨⟨hU3, huU⟩, (same T hT3 U hU3).mp hr⟩
      · rintro ⟨⟨hU3, huU⟩, hc⟩; exact ⟨hU3, huU, (same T hT3 U hU3).mpr hc⟩
    have eq_Aord : ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card =
        ∑ P ∈ X.powersetCard 2, adj P := Aord_eq_sum_adj c same
    have hsum_adj : Def' + ∑ P ∈ X.powersetCard 2, adj P = 22644 := by
      dsimp only [Def']
      rw [← sum_add_distrib]
      have hcongr : ∑ P ∈ X.powersetCard 2, ((34 - adj P) + adj P) = ∑ _P ∈ X.powersetCard 2, 34 :=
        sum_congr rfl fun P hP => Nat.sub_add_cancel (adj_le_34 size gp hP)
      rw [hcongr, sum_const, smul_eq_mul, card_powersetCard, size]
      decide
    have hDef_eq : Def' = 22644 - ((X.powersetCard 3 ×ˢ X.powersetCard 3).filter
        (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1 ∧ (x.1 ∩ x.2).card = 2)).card := by
      rw [eq_Aord]; omega
    have eq_D4 : ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card =
        ((X.powersetCard 4).filter (fun Q => 1 ≤ ((Q.powersetCard 3 ×ˢ Q.powersetCard 3).filter
          (fun x => x.2 ≠ x.1 ∧ c x.2 = c x.1)).card)).card := by
      congr 1; apply filter_congr; intro Q hQ
      have qx := (mem_powersetCard.mp hQ).1
      constructor
      · intro hbad
        unfold HasDistinctCircumradii at hbad
        push Not at hbad
        obtain ⟨p, hp, q, hq, hpc, hqc, hne, r, hrp, hrq⟩ := hbad
        have hp3 := mem_powersetCard.mpr ⟨hp.trans qx, hpc⟩
        have hq3 := mem_powersetCard.mpr ⟨hq.trans qx, hqc⟩
        exact card_pos.mpr ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_powersetCard.mpr ⟨hp, hpc⟩, mem_powersetCard.mpr ⟨hq, hqc⟩⟩,
          hne.symm, (same p hp3 q hq3).mp ⟨r, hrp, hrq⟩⟩⟩
      · intro hpos
        obtain ⟨x, hx⟩ := card_pos.mp hpos
        obtain ⟨hxP, hne, hcol⟩ := mem_filter.mp hx
        obtain ⟨hx1, hx2⟩ := mem_product.mp hxP
        have hx1m := mem_powersetCard.mp hx1
        have hx2m := mem_powersetCard.mp hx2
        obtain ⟨r, hr1, hr2⟩ := (same x.1 (mem_powersetCard.mpr ⟨hx1m.1.trans qx, hx1m.2⟩)
          x.2 (mem_powersetCard.mpr ⟨hx2m.1.trans qx, hx2m.2⟩)).mpr hcol
        intro hdist
        exact hdist x.1 hx1m.1 x.2 hx2m.1 hx1m.2 hx2m.2 hne.symm r hr1 hr2
    have h2D : 2 * ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)).card ≤
        ∑ P ∈ X.powersetCard 2, adj P := two_D_le_adj
    rw [eq_D4] at h2D
    rw [← hDef_eq] at hb5
    have hE1_ge : 288600 ≤ E1 := eq_E1.symm ▸ hE1c
    have hE1_fan : E1 + 18 * Def' ≤ 803862 := by rw [eq_E1]; exact hb5
    have hDef_le : Def' ≤ 13320 := by
      have hE1_eq : E1c = ∑ u ∈ X, ∑ g ∈ (X.powersetCard 3).filter (u ∈ ·),
          ((((X.powersetCard 3).filter (u ∈ ·)).filter (fun q => c q = c g)).card - 1) := rfl
      omega
    have hbip : ∀ u ∈ X, ∀ v ∈ X.erase u, adj {u, v} ≤ 2 * min
        (((X \ {u, v}).filter (fun z => 0 < ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
          ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1)))).card)
        (((X \ {u, v}).filter (fun z => ((v 0 - u 0) * (z 1 - u 1) - (v 1 - u 1) * (z 0 - u 0)) *
          ((z 0 - u 0) * (z 0 - v 0) + (z 1 - u 1) * (z 1 - v 1)) < 0)).card) :=
      fun _ hu _ hv => adj_le_two_min_sig gp hu hv
    have hpath3 : ∀ b₁ ∈ X, ∀ b₂ ∈ X, ∀ b₃ ∈ X, ∀ b₄ ∈ X, ({b₁, b₂, b₃, b₄} : Finset ℝ²).card = 4 →
        (b₁ + b₃ = b₂ + b₄ ∧ ∀ v ∈ X \ {b₁, b₂, b₃, b₄}, ∀ t,
          OnCircleOfRadius {v, b₁, b₂} t → OnCircleOfRadius {v, b₂, b₃} t →
          OnCircleOfRadius {v, b₃, b₄} t → OnCircleOfRadius {v, b₄, b₁} t) ∨
        (b₁ + b₃ ≠ b₂ + b₄ ∧ ((X \ {b₁, b₂, b₃, b₄}).filter (fun v => ∃ t,
          OnCircleOfRadius {v, b₁, b₂} t ∧ OnCircleOfRadius {v, b₂, b₃} t ∧
          OnCircleOfRadius {v, b₃, b₄} t)).card ≤ 2) :=
      fun _ hb₁ _ hb₂ _ hb₃ _ hb₄ h4 => fan_path3_dichotomy gp hb₁ hb₂ hb₃ hb₄ h4
    have hout := outside_pairs_396 size gp hKX hKc r
    by_cases hKdense : ∃ w ∈ K, ∃ s : ℝ, s ≠ r ∧
        13 ≤ (((X.erase w).powersetCard 2).filter (fun P => OnCircleOfRadius (insert w P) s)).card
    · exact h1 X size gp hDef_le hE1_ge hE1_fan hbip hpath3
        a ha r hrich K hKX haK hKc hfaces hsat hout M hMsub hMc hMdisj hMout hKdense
    · have hKsparse : ∀ w ∈ K, ∀ s : ℝ, s ≠ r →
          (((X.erase w).powersetCard 2).filter (fun P => OnCircleOfRadius (insert w P) s)).card ≤ 12 := by
        intro w hw s hsr
        by_contra hlt
        exact hKdense ⟨w, hw, s, hsr, by omega⟩
      obtain ⟨u, huX, r₁, r₂, hr12, hu1, hu2⟩ := htwo
      have huK : u ∉ K := by
        intro huin
        by_cases h1r : r₁ = r
        · have h2r : r₂ ≠ r := fun h => hr12 (h1r.trans h.symm)
          exact absurd hu2 (by have := hKsparse u huin r₂ h2r; omega)
        · exact absurd hu1 (by have := hKsparse u huin r₁ h1r; omega)
      exact h2 X size gp hDef_le hE1_ge hE1_fan hbip hpath3
        a ha r hrich K hKX haK hKc hfaces hsat hout M hMsub hMc hMdisj hMout
        hKsparse ⟨u, mem_sdiff.mpr ⟨huX, huK⟩, r₁, r₂, hr12, hu1, hu2⟩
end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R1_H1_R1
