import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# J1 : comptage de portes (cœur combinatoire de Sperner)

Sommets `V`, étiquettes `ℓ : V → ℕ`. Une *cellule* est une partie de `n+1` sommets, une *porte*
est une partie `d` de `n` sommets dont les étiquettes sont exactement `{0,…,n-1}`.
Une cellule d'étiquettes `{0..n}` contient 1 porte ; d'étiquettes `{0..n-1}`, 2 portes ; sinon 0.
-/

open Finset

namespace Kakutani

variable {V : Type*} [DecidableEq V]

/-- Les portes d'une cellule `c` : ses faces à `n` sommets étiquetées `{0..n-1}`. -/
def doorsOf (ℓ : V → ℕ) (n : ℕ) (c : Finset V) : Finset (Finset V) :=
  (c.powersetCard n).filter (fun d => d.image ℓ = range n)

theorem doorsOf_card_eq (ℓ : V → ℕ) (n : ℕ) (c : Finset V) (hc : c.card = n + 1) :
    (doorsOf ℓ n c).card = (c.filter fun v => (c.erase v).image ℓ = range n).card := by
  symm
  refine Finset.card_bij (fun v _ => c.erase v) ?_ ?_ ?_
  · intro v hv
    simp only [mem_filter] at hv
    simp only [doorsOf, mem_filter, mem_powersetCard]
    exact ⟨⟨erase_subset _ _, by rw [card_erase_of_mem hv.1, hc]; rfl⟩, hv.2⟩
  · intro v hv w hw h
    exact (erase_injOn c) (mem_filter.1 hv).1 (mem_filter.1 hw).1 h
  · intro d hd
    simp only [doorsOf, mem_filter, mem_powersetCard] at hd
    obtain ⟨⟨hsub, hcard⟩, himg⟩ := hd
    have h1 : (c \ d).card = 1 := by
      rw [card_sdiff_of_subset hsub, hc, hcard]; omega
    obtain ⟨v, hv⟩ := card_eq_one.1 h1
    have hvc : v ∈ c := (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1
    have hd' : d = c.erase v := by
      ext x
      constructor
      · intro hx
        refine mem_erase.2 ⟨?_, hsub hx⟩
        rintro rfl
        exact (mem_sdiff.1 (hv ▸ mem_singleton_self x)).2 hx
      · intro hx
        obtain ⟨hne, hxc⟩ := mem_erase.1 hx
        by_contra hxd
        have : x ∈ c \ d := mem_sdiff.2 ⟨hxc, hxd⟩
        rw [hv] at this
        exact hne (mem_singleton.1 this)
    exact ⟨v, mem_filter.2 ⟨hvc, hd' ▸ himg⟩, hd'.symm⟩

theorem doorsOf_card_mod_two (ℓ : V → ℕ) (n : ℕ) (c : Finset V) (hc : c.card = n + 1)
    (hl : ∀ v ∈ c, ℓ v ≤ n) :
    (doorsOf ℓ n c).card % 2 = if c.image ℓ = range (n + 1) then 1 else 0 := by
  rw [doorsOf_card_eq ℓ n c hc]
  have hI : c.image ℓ ⊆ range (n + 1) := by
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact mem_range.2 (Nat.lt_succ_of_le (hl v hv))
  have hsub : ∀ v ∈ c, (c.erase v).image ℓ ⊆ c.image ℓ :=
    fun v _ => image_subset_image (erase_subset _ _)
  by_cases h1 : c.image ℓ = range (n + 1)
  · rw [if_pos h1]
    have hinj : Set.InjOn ℓ c := by
      have : (c.image ℓ).card = c.card := by rw [h1, card_range, hc]
      exact card_image_iff.mp this
    have key : ∀ v ∈ c, ((c.erase v).image ℓ = range n ↔ ℓ v = n) := by
      intro v hv
      have e : (c.erase v).image ℓ = (c.image ℓ).erase (ℓ v) := by
        ext x
        simp only [mem_image, mem_erase]
        constructor
        · rintro ⟨w, ⟨hw, hwc⟩, rfl⟩
          exact ⟨fun h => hw (hinj hwc hv h), w, hwc, rfl⟩
        · rintro ⟨hx, w, hwc, rfl⟩
          exact ⟨w, ⟨fun h => hx (h ▸ rfl), hwc⟩, rfl⟩
      rw [e, h1]
      constructor
      · intro h
        by_contra hne
        have : n ∈ (range (n + 1)).erase (ℓ v) :=
          mem_erase.2 ⟨fun h' => hne h'.symm, mem_range.2 (Nat.lt_succ_self n)⟩
        rw [h] at this
        simp at this
      · intro h
        rw [h]
        ext x
        simp only [mem_erase, mem_range]
        omega
    have hn : n ∈ c.image ℓ := by rw [h1]; exact mem_range.2 (Nat.lt_succ_self n)
    obtain ⟨a, ha, han⟩ := mem_image.1 hn
    have : c.filter (fun v => (c.erase v).image ℓ = range n) = {a} := by
      ext v
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hv, h⟩
        exact hinj hv ha (((key v hv).1 h).trans han.symm)
      · rintro rfl
        exact ⟨ha, (key v ha).2 han⟩
    rw [this]; rfl
  · rw [if_neg h1]
    by_cases h2 : c.image ℓ = range n
    · -- deux portes
      obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℕ, ∀ i, f i = (c.filter (fun v => ℓ v = i)).card :=
        ⟨_, fun _ => rfl⟩
      have hsum : ∑ i ∈ c.image ℓ, f i = n + 1 := by
        rw [← hc, card_eq_sum_card_image ℓ c]
        exact sum_congr rfl (fun i _ => (hfdef i))
      have hpos : ∀ i ∈ c.image ℓ, 1 ≤ f i := by
        intro i hi
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hi
        rw [hfdef]
        exact card_pos.2 ⟨v, mem_filter.2 ⟨hv, rfl⟩⟩
      have hg : ∑ i ∈ c.image ℓ, (f i - 1) = 1 := by
        have h3 : ∑ i ∈ c.image ℓ, f i = ∑ i ∈ c.image ℓ, ((f i - 1) + 1) :=
          sum_congr rfl (fun i hi => by have := hpos i hi; omega)
        have hcardI : (c.image ℓ).card = n := by rw [h2, card_range]
        rw [sum_add_distrib, sum_const, hcardI, smul_eq_mul, mul_one, hsum] at h3
        omega
      obtain ⟨i0, hi0, hi0g⟩ : ∃ i0 ∈ c.image ℓ, 1 ≤ f i0 - 1 := by
        by_contra hcon
        push_neg at hcon
        have : ∑ i ∈ c.image ℓ, (f i - 1) = 0 :=
          sum_eq_zero (fun i hi => by have := hcon i hi; omega)
        omega
      have hi0le : f i0 - 1 ≤ 1 := hg ▸ single_le_sum (f := fun i => f i - 1) (fun _ _ => Nat.zero_le _) hi0
      have hf2 : f i0 = 2 := by omega
      have hrest : ∀ j ∈ c.image ℓ, j ≠ i0 → f j = 1 := by
        intro j hj hji
        have hs := add_sum_erase (c.image ℓ) (fun i => f i - 1) hi0
        have h0 : ∑ i ∈ (c.image ℓ).erase i0, (f i - 1) = 0 := by omega
        have := (sum_eq_zero_iff.1 h0) j (mem_erase.2 ⟨hji, hj⟩)
        have := hpos j hj
        omega
      have hT : c.filter (fun v => (c.erase v).image ℓ = range n)
          = c.filter (fun v => ℓ v = i0) := by
        ext v
        simp only [mem_filter]
        constructor
        · rintro ⟨hv, h⟩
          refine ⟨hv, ?_⟩
          have hmem : ℓ v ∈ range n := h2 ▸ mem_image_of_mem ℓ hv
          rw [← h] at hmem
          obtain ⟨w, hw, hwv⟩ := mem_image.1 hmem
          obtain ⟨hwne, hwc⟩ := mem_erase.1 hw
          have hfv : 1 < f (ℓ v) := by
            rw [hfdef]
            exact one_lt_card.2 ⟨v, mem_filter.2 ⟨hv, rfl⟩, w, mem_filter.2 ⟨hwc, hwv⟩,
              fun e => hwne e.symm⟩
          by_contra hne
          have := hrest (ℓ v) (mem_image_of_mem ℓ hv) hne
          omega
        · rintro ⟨hv, hl0⟩
          refine ⟨hv, ?_⟩
          have hlt : 1 < (c.filter (fun u => ℓ u = i0)).card := by rw [← hfdef]; omega
          obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 hlt
          obtain ⟨hac, hal⟩ := mem_filter.1 ha
          obtain ⟨hbc, hbl⟩ := mem_filter.1 hb
          have hex : ∃ w ∈ c, w ≠ v ∧ ℓ w = ℓ v := by
            by_cases hav : a = v
            · exact ⟨b, hbc, fun e => hab (hav.trans e.symm), hbl.trans hl0.symm⟩
            · exact ⟨a, hac, hav, hal.trans hl0.symm⟩
          obtain ⟨w, hwc, hwv, hwl⟩ := hex
          have hmem : ℓ v ∈ (c.erase v).image ℓ :=
            mem_image.2 ⟨w, mem_erase.2 ⟨hwv, hwc⟩, hwl⟩
          apply Subset.antisymm (h2 ▸ hsub v hv)
          intro x hx
          obtain ⟨u, hu, rfl⟩ := mem_image.1 (h2 ▸ hx : x ∈ c.image ℓ)
          by_cases huv : u = v
          · exact huv ▸ hmem
          · exact mem_image.2 ⟨u, mem_erase.2 ⟨huv, hu⟩, rfl⟩
      rw [hT, ← hfdef, hf2]
    · have : c.filter (fun v => (c.erase v).image ℓ = range n) = ∅ := by
        refine filter_eq_empty_iff.2 ?_
        intro v hv h
        apply h2
        apply Subset.antisymm
        · intro x hx
          by_cases hxn : x = n
          · subst hxn
            exfalso
            apply h1
            apply Subset.antisymm hI
            intro y hy
            rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 hy) with hy' | hy'
            · exact hsub v hv (h ▸ mem_range.2 hy')
            · exact hy' ▸ hx
          · have := hI hx
            simp only [mem_range] at this ⊢
            omega
        · exact h ▸ hsub v hv
      rw [this]; rfl

/-- Parité de Sperner (comptage de portes) : si chaque porte `d` est dans un nombre de cellules
de parité « 1 si `d ∈ B` (bord), 0 sinon », alors le nombre de cellules d'étiquettes `{0..n}`
a la parité du nombre de portes du bord. -/
theorem sperner_parity (C : Finset (Finset V)) (n : ℕ) (ℓ : V → ℕ)
    (hC : ∀ c ∈ C, c.card = n + 1) (hℓ : ∀ c ∈ C, ∀ v ∈ c, ℓ v ≤ n) (B : Finset (Finset V))
    (hpar : ∀ d : Finset V, d.card = n → d.image ℓ = range n →
      (C.filter (fun c => d ⊆ c)).card % 2 = if d ∈ B then 1 else 0) :
    (C.filter (fun c => c.image ℓ = range (n + 1))).card % 2
      = (B.filter (fun d => d.card = n ∧ d.image ℓ = range n)).card % 2 := by
  set D : Finset (Finset V) := C.biUnion (fun c => doorsOf ℓ n c) with hD
  have hDdoor : ∀ d ∈ D, d.card = n ∧ d.image ℓ = range n := by
    intro d hd
    obtain ⟨c, _, hc⟩ := mem_biUnion.1 hd
    simp only [doorsOf, mem_filter, mem_powersetCard] at hc
    exact ⟨hc.1.2, hc.2⟩
  have hdoors : ∀ c ∈ C, doorsOf ℓ n c = D.filter (fun d => d ⊆ c) := by
    intro c hc
    ext d
    simp only [mem_filter]
    constructor
    · intro h
      refine ⟨mem_biUnion.2 ⟨c, hc, h⟩, ?_⟩
      simp only [doorsOf, mem_filter, mem_powersetCard] at h
      exact h.1.1
    · rintro ⟨hdD, hdc⟩
      obtain ⟨h1, h2⟩ := hDdoor d hdD
      simp only [doorsOf, mem_filter, mem_powersetCard]
      exact ⟨⟨hdc, h1⟩, h2⟩
  have hdouble : ∑ c ∈ C, (doorsOf ℓ n c).card = ∑ d ∈ D, (C.filter (fun c => d ⊆ c)).card := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := C) (t := D) (fun c d => d ⊆ c)
    simp only [bipartiteAbove, bipartiteBelow] at this
    rw [← this]
    exact sum_congr rfl (fun c hc => by rw [hdoors c hc])
  have hL : (∑ c ∈ C, (doorsOf ℓ n c).card) % 2
      = (C.filter (fun c => c.image ℓ = range (n + 1))).card % 2 := by
    rw [Finset.sum_nat_mod]
    rw [sum_congr rfl (fun c hc => doorsOf_card_mod_two ℓ n c (hC c hc) (hℓ c hc))]
    rw [sum_boole]
    simp
  have hR : (∑ d ∈ D, (C.filter (fun c => d ⊆ c)).card) % 2
      = (D.filter (fun d => d ∈ B)).card % 2 := by
    rw [Finset.sum_nat_mod]
    rw [sum_congr rfl (fun d hd => hpar d (hDdoor d hd).1 (hDdoor d hd).2)]
    rw [sum_boole]
    simp
  have hset : D.filter (fun d => d ∈ B) = B.filter (fun d => d.card = n ∧ d.image ℓ = range n) := by
    ext d
    simp only [mem_filter]
    constructor
    · rintro ⟨hd, hB⟩
      exact ⟨hB, hDdoor d hd⟩
    · rintro ⟨hB, h1, h2⟩
      refine ⟨?_, hB⟩
      have hp := hpar d h1 h2
      rw [if_pos hB] at hp
      have hne : (C.filter (fun c => d ⊆ c)).Nonempty := by
        rw [← card_pos]; omega
      obtain ⟨c, hc⟩ := hne
      obtain ⟨hcC, hdc⟩ := mem_filter.1 hc
      refine mem_biUnion.2 ⟨c, hcC, ?_⟩
      simp only [doorsOf, mem_filter, mem_powersetCard]
      exact ⟨⟨hdc, h1⟩, h2⟩
  rw [← hL, hdouble, hR, hset]

end Kakutani

