import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61359

def step (A : Set (Set (Fin 5 × Fin 5))) (g : Set (Fin 5 × Fin 5) × Set (Fin 5 × Fin 5) × Bool) :
    Set (Set (Fin 5 × Fin 5)) :=
  A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)}

def Closed (P : Set (Fin 5 × Fin 5) → Prop) : Prop := ∀ a b, P a → P b → P (a ∩ b) ∧ P (a ∪ b)

def IsRow (t : Set (Fin 5 × Fin 5)) : Prop := ∃ a : Set (Fin 5), t = {p | p.1 ∈ a}

def IsCol (t : Set (Fin 5 × Fin 5)) : Prop := ∃ a : Set (Fin 5), t = {p | p.2 ∈ a}

def Free : Set (Set (Fin 5 × Fin 5)) := {t | IsRow t ∨ IsCol t}

open Classical in
theorem frontier (gs : List (Set (Fin 5 × Fin 5) × Set (Fin 5 × Fin 5) × Bool)) :
    ∀ (A : Set (Set (Fin 5 × Fin 5))) (W : List (Set (Fin 5 × Fin 5))),
    (∀ w ∈ W, w ∈ gs.foldl step A) →
    ∃ V : List (Set (Fin 5 × Fin 5)), (∀ v ∈ V, v ∈ A) ∧ V.length ≤ W.length + gs.length ∧
      ∀ P, Closed P → (∀ v ∈ V, P v) → ∀ w ∈ W, P w := by
  induction gs with
  | nil =>
    intro A W h
    exact ⟨W, h, by simp, fun _ _ hv => hv⟩
  | cons g gs ih =>
    intro A W h
    obtain ⟨V, hVA, hlen, hP⟩ := ih (step A g) W h
    by_cases hex : ∃ v ∈ V, v ∉ A
    · obtain ⟨v0, hv0, hv0A⟩ := hex
      have hin : g.1 ∈ A ∧ g.2.1 ∈ A := by
        rcases hVA v0 hv0 with h1 | ⟨h1, h2, _⟩
        · exact absurd h1 hv0A
        · exact ⟨h1, h2⟩
      refine ⟨g.1 :: g.2.1 :: V.filter (fun v => decide (v ∈ A)), ?_, ?_, ?_⟩
      · intro v hv
        simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hv
        rcases hv with rfl | rfl | ⟨_, hv⟩
        · exact hin.1
        · exact hin.2
        · exact hv
      · have hlt : (V.filter (fun v => decide (v ∈ A))).length < V.length :=
          List.length_filter_lt_length_iff_exists.2 ⟨v0, hv0, by simpa using hv0A⟩
        simp only [List.length_cons]
        omega
      · intro P hc hv
        refine hP P hc ?_
        intro v hvV
        by_cases hvA : v ∈ A
        · exact hv v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_filter.2 ⟨hvV, by simpa using hvA⟩)))
        · rcases hVA v hvV with h1 | ⟨_, _, h3⟩
          · exact absurd h1 hvA
          · have p1 := hv g.1 (List.mem_cons_self ..)
            have p2 := hv g.2.1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
            rw [h3]
            split
            · exact (hc _ _ p1 p2).1
            · exact (hc _ _ p1 p2).2
    · push_neg at hex
      refine ⟨V, hex, ?_, hP⟩
      simp only [List.length_cons]
      omega

open Classical in
theorem rows_case (M : Nat) (n : Nat) (r : Fin n → Fin 5) (V : List (Set (Fin 5 × Fin 5)))
    (hV : ∀ v ∈ V, v ∈ Free) (hrow : (V.filter (fun v => decide (IsRow v))).length ≤ 3)
    (use : ∀ P, Closed P → (∀ v ∈ V, P v) → P {p : Fin 5 × Fin 5 | Nat.testBit M (5 * p.1.val + p.2.val) = true})
    (bad : ∀ φ : Fin n → Bool × Bool × Bool, ∃ k l : Fin n,
      ((φ k).1 = true → (φ l).1 = true) ∧ ((φ k).2.1 = true → (φ l).2.1 = true) ∧
      ((φ k).2.2 = true → (φ l).2.2 = true) ∧
      ∃ j : Fin 5, Nat.testBit M (5 * (r k).val + j.val) = true ∧
        Nat.testBit M (5 * (r l).val + j.val) = false) : False := by
  set R := V.filter (fun v => decide (IsRow v)) with hR
  let t : Nat → Set (Fin 5 × Fin 5) := fun m => R.getD m ∅
  obtain ⟨k, l, h0, h1, h2, j, hk, hl⟩ := bad (fun k =>
    (decide ((r k, (0 : Fin 5)) ∈ t 0), decide ((r k, (0 : Fin 5)) ∈ t 1),
      decide ((r k, (0 : Fin 5)) ∈ t 2)))
  simp only [decide_eq_true_eq] at h0 h1 h2
  have hP : ∀ j' : Fin 5, ((r k, j') : Fin 5 × Fin 5) ∈
      {p : Fin 5 × Fin 5 | Nat.testBit M (5 * p.1.val + p.2.val) = true} →
      ((r l, j') : Fin 5 × Fin 5) ∈ {p : Fin 5 × Fin 5 | Nat.testBit M (5 * p.1.val + p.2.val) = true} := by
    refine use (fun z => ∀ j', ((r k, j') : Fin 5 × Fin 5) ∈ z → ((r l, j') : Fin 5 × Fin 5) ∈ z) ?_ ?_
    · intro a b ha hb
      exact ⟨fun j' h => ⟨ha j' h.1, hb j' h.2⟩, fun j' h => h.imp (ha j') (hb j')⟩
    · intro v hv j' hj'
      rcases hV v hv with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have hvR : {p : Fin 5 × Fin 5 | p.1 ∈ a} ∈ R :=
          List.mem_filter.2 ⟨hv, decide_eq_true (⟨a, rfl⟩ : IsRow {p : Fin 5 × Fin 5 | p.1 ∈ a})⟩
        obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hvR
        have hm3 : m < 3 := lt_of_lt_of_le hm hrow
        have ht : t m = {p : Fin 5 × Fin 5 | p.1 ∈ a} := by
          show R.getD m ∅ = _
          rw [List.getD_eq_getElem _ _ hm, hget]
        have hk0 : ((r k, (0 : Fin 5)) : Fin 5 × Fin 5) ∈ t m := by rw [ht]; exact hj'
        have hl0 : ((r l, (0 : Fin 5)) : Fin 5 × Fin 5) ∈ t m := by
          have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact h0 hk0
          · exact h1 hk0
          · exact h2 hk0
        rw [ht] at hl0
        exact hl0
      · exact hj'
  have hl' : Nat.testBit M (5 * (r l).val + j.val) = true := hP j hk
  rw [hl'] at hl
  exact Bool.noConfusion hl

open Classical in
theorem cols_case (M : Nat) (n : Nat) (c : Fin n → Fin 5) (V : List (Set (Fin 5 × Fin 5)))
    (hV : ∀ v ∈ V, v ∈ Free) (hcol : (V.filter (fun v => !decide (IsRow v))).length ≤ 3)
    (use : ∀ P, Closed P → (∀ v ∈ V, P v) → P {p : Fin 5 × Fin 5 | Nat.testBit M (5 * p.1.val + p.2.val) = true})
    (bad : ∀ φ : Fin n → Bool × Bool × Bool, ∃ k l : Fin n,
      ((φ k).1 = true → (φ l).1 = true) ∧ ((φ k).2.1 = true → (φ l).2.1 = true) ∧
      ((φ k).2.2 = true → (φ l).2.2 = true) ∧
      ∃ i : Fin 5, Nat.testBit M (5 * i.val + (c k).val) = true ∧
        Nat.testBit M (5 * i.val + (c l).val) = false) : False := by
  set C := V.filter (fun v => !decide (IsRow v)) with hC
  let t : Nat → Set (Fin 5 × Fin 5) := fun m => C.getD m ∅
  obtain ⟨k, l, h0, h1, h2, i, hk, hl⟩ := bad (fun k =>
    (decide (((0 : Fin 5), c k) ∈ t 0), decide (((0 : Fin 5), c k) ∈ t 1),
      decide (((0 : Fin 5), c k) ∈ t 2)))
  simp only [decide_eq_true_eq] at h0 h1 h2
  have hP : ∀ i' : Fin 5, ((i', c k) : Fin 5 × Fin 5) ∈
      {p : Fin 5 × Fin 5 | Nat.testBit M (5 * p.1.val + p.2.val) = true} →
      ((i', c l) : Fin 5 × Fin 5) ∈ {p : Fin 5 × Fin 5 | Nat.testBit M (5 * p.1.val + p.2.val) = true} := by
    refine use (fun z => ∀ i', ((i', c k) : Fin 5 × Fin 5) ∈ z → ((i', c l) : Fin 5 × Fin 5) ∈ z) ?_ ?_
    · intro a b ha hb
      exact ⟨fun i' h => ⟨ha i' h.1, hb i' h.2⟩, fun i' h => h.imp (ha i') (hb i')⟩
    · intro v hv i' hi'
      by_cases hrw : IsRow v
      · obtain ⟨a, rfl⟩ := hrw
        exact hi'
      · have hcl : IsCol v := (hV v hv).resolve_left hrw
        obtain ⟨a, rfl⟩ := hcl
        have hvC : {p : Fin 5 × Fin 5 | p.2 ∈ a} ∈ C :=
          List.mem_filter.2 ⟨hv, by simpa using hrw⟩
        obtain ⟨m, hm, hget⟩ := List.getElem_of_mem hvC
        have hm3 : m < 3 := lt_of_lt_of_le hm hcol
        have ht : t m = {p : Fin 5 × Fin 5 | p.2 ∈ a} := by
          show C.getD m ∅ = _
          rw [List.getD_eq_getElem _ _ hm, hget]
        have hk0 : (((0 : Fin 5), c k) : Fin 5 × Fin 5) ∈ t m := by rw [ht]; exact hi'
        have hl0 : (((0 : Fin 5), c l) : Fin 5 × Fin 5) ∈ t m := by
          have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
          rcases this with rfl | rfl | rfl
          · exact h0 hk0
          · exact h1 hk0
          · exact h2 hk0
        rw [ht] at hl0
        exact hl0
  have hl' : Nat.testBit M (5 * i.val + (c l).val) = true := hP i hk
  rw [hl'] at hl
  exact Bool.noConfusion hl

theorem split_len {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter (fun a => !p a)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := split_len p l
    cases h : p a
    · simp [List.filter_cons, h]
      omega
    · simp [List.filter_cons, h]
      omega

open Classical in
theorem impossible (M : Nat) (gs : List (Set (Fin 5 × Fin 5) × Set (Fin 5 × Fin 5) × Bool))
    (hlen : gs.length ≤ 6)
    (hT : {p : Fin 5 × Fin 5 | Nat.testBit M (5 * p.1.val + p.2.val) = true} ∈ gs.foldl step Free)
    (nr : Nat) (r : Fin nr → Fin 5) (nc : Nat) (c : Fin nc → Fin 5)
    (badR : ∀ φ : Fin nr → Bool × Bool × Bool, ∃ k l : Fin nr,
      ((φ k).1 = true → (φ l).1 = true) ∧ ((φ k).2.1 = true → (φ l).2.1 = true) ∧
      ((φ k).2.2 = true → (φ l).2.2 = true) ∧
      ∃ j : Fin 5, Nat.testBit M (5 * (r k).val + j.val) = true ∧
        Nat.testBit M (5 * (r l).val + j.val) = false)
    (badC : ∀ φ : Fin nc → Bool × Bool × Bool, ∃ k l : Fin nc,
      ((φ k).1 = true → (φ l).1 = true) ∧ ((φ k).2.1 = true → (φ l).2.1 = true) ∧
      ((φ k).2.2 = true → (φ l).2.2 = true) ∧
      ∃ i : Fin 5, Nat.testBit M (5 * i.val + (c k).val) = true ∧
        Nat.testBit M (5 * i.val + (c l).val) = false) : False := by
  obtain ⟨V, hVF, hcard, hP⟩ := frontier gs Free [{p : Fin 5 × Fin 5 | Nat.testBit M (5 * p.1.val + p.2.val) = true}]
    (by simpa using hT)
  have use : ∀ P, Closed P → (∀ v ∈ V, P v) →
      P {p : Fin 5 × Fin 5 | Nat.testBit M (5 * p.1.val + p.2.val) = true} :=
    fun P h1 h2 => hP P h1 h2 _ (List.mem_singleton_self _)
  have hV7 : V.length ≤ 7 := by
    simp only [List.length_singleton] at hcard
    omega
  have hsplit := split_len (fun v => decide (IsRow v)) V
  by_cases h : (V.filter (fun v => decide (IsRow v))).length ≤ 3
  · exact rows_case M nr r V hVF h use badR
  · have h' : (V.filter (fun v => !decide (IsRow v))).length ≤ 3 := by omega
    exact cols_case M nc c V hVF h' use badC

def rr : Fin 4 → Fin 5 := ![0, 1, 3, 4]

def cc : Fin 4 → Fin 5 := ![0, 1, 2, 3]

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
theorem badR : ∀ φ : Fin 4 → Bool × Bool × Bool, ∃ k l : Fin 4,
    ((φ k).1 = true → (φ l).1 = true) ∧ ((φ k).2.1 = true → (φ l).2.1 = true) ∧
    ((φ k).2.2 = true → (φ l).2.2 = true) ∧
    ∃ j : Fin 5, Nat.testBit 30227681 (5 * (rr k).val + j.val) = true ∧
      Nat.testBit 30227681 (5 * (rr l).val + j.val) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
theorem badC : ∀ φ : Fin 4 → Bool × Bool × Bool, ∃ k l : Fin 4,
    ((φ k).1 = true → (φ l).1 = true) ∧ ((φ k).2.1 = true → (φ l).2.1 = true) ∧
    ((φ k).2.2 = true → (φ l).2.2 = true) ∧
    ∃ i : Fin 5, Nat.testBit 30227681 (5 * i.val + (cc k).val) = true ∧
      Nat.testBit 30227681 (5 * i.val + (cc l).val) = false := by
  decide +kernel

end PEqualNP.Outside.L_meta_61359

theorem PEqualNP.Outside.L_meta_61359 : (¬ (∃ gs : List ((Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool),
  gs.length ≤ 6 ∧
  {p : Fin 5 × Fin 5 | Nat.testBit 30227681 (5 * p.1.val + p.2.val) = true} ∈
    gs.foldl
      (fun (A : Set (Set (Fin 5 × Fin 5))) (g : (Set (Fin 5 × Fin 5)) × (Set (Fin 5 × Fin 5)) × Bool) =>
        A ∪ {z | g.1 ∈ A ∧ g.2.1 ∈ A ∧ z = (if g.2.2 then g.1 ∩ g.2.1 else g.1 ∪ g.2.1)})
      {t | (∃ a : Set (Fin 5), t = {p | p.1 ∈ a}) ∨ (∃ a : Set (Fin 5), t = {p | p.2 ∈ a})})) := by
  rintro ⟨gs, hlen, hmem⟩
  exact PEqualNP.Outside.L_meta_61359.impossible 30227681 gs hlen hmem 4 PEqualNP.Outside.L_meta_61359.rr 4 PEqualNP.Outside.L_meta_61359.cc PEqualNP.Outside.L_meta_61359.badR PEqualNP.Outside.L_meta_61359.badC
