import Mathlib
import Target

open SimpleGraph

abbrev SmallEdge (n : Nat) := Fin n × Fin n

/-- Test whether an edge meets the selected vertex. -/
def smallIncident {n : Nat} (v : Fin n) (e : SmallEdge n) : Bool :=
  e.1 == v || e.2 == v

def smallDegree {n : Nat} (v : Fin n) (es : List (SmallEdge n)) : Nat :=
  (es.filter (smallIncident v)).length

def smallSpend {n : Nat} (need : Fin n → Nat) (e : SmallEdge n) (v : Fin n) : Nat :=
  if smallIncident v e then need v - 1 else need v

/-- Enumerate edge subsets that meet the remaining degree requirements. -/
def smallCompletions {n : Nat} : List (SmallEdge n) → (Fin n → Nat) →
    List (List (SmallEdge n))
  | [], need => if ∀ v, need v = 0 then [[]] else []
  | e :: es, need =>
    if smallDegree e.1 (e :: es) < need e.1 ∨ smallDegree e.2 (e :: es) < need e.2 then []
    else smallCompletions es need ++
      if need e.1 = 0 ∨ need e.2 = 0 then []
      else (smallCompletions es (smallSpend need e)).map (e :: ·)

theorem smallDegree_filter_le {n : Nat} (es : List (SmallEdge n))
    (keep : SmallEdge n → Bool) (v : Fin n) :
    smallDegree v (es.filter keep) ≤ smallDegree v es := by
  unfold smallDegree
  simp only [List.filter_filter]
  rw [show (fun x => smallIncident v x && keep x) = (fun x => keep x && smallIncident v x) by
    funext x; exact Bool.and_comm .., ← List.filter_filter]
  exact List.length_filter_le _ _

theorem smallCompletions_complete {n : Nat} (es : List (SmallEdge n))
    (keep : SmallEdge n → Bool) (need : Fin n → Nat)
    (h : ∀ v, need v = smallDegree v (es.filter keep)) :
    es.filter keep ∈ smallCompletions es need := by
  induction es generalizing need with
  | nil =>
    simp [smallCompletions, smallDegree] at h ⊢
    exact h
  | cons e es ih =>
    have hbound₁ : need e.1 ≤ smallDegree e.1 (e :: es) := by
      rw [h]
      apply smallDegree_filter_le
    have hbound₂ : need e.2 ≤ smallDegree e.2 (e :: es) := by
      rw [h]
      apply smallDegree_filter_le
    simp only [smallCompletions, Nat.not_lt_of_ge hbound₁, Nat.not_lt_of_ge hbound₂,
      or_self, ite_false, List.mem_append]
    cases hk : keep e with
    | false =>
      simp only [List.filter_cons, hk, Bool.false_eq_true, ite_false] at h ⊢
      exact Or.inl (ih need h)
    | true =>
      simp only [List.filter_cons, hk, ite_true] at h ⊢
      have hstep (v : Fin n) :
          need v = (if smallIncident v e then 1 else 0) +
            smallDegree v (es.filter keep) := by
        have hv := h v
        cases hi : smallIncident v e <;>
          simpa only [smallDegree, List.filter_cons, hi, Bool.false_eq_true,
            ite_false, ite_true, List.length_cons, Nat.zero_add, Nat.add_zero, Nat.add_comm] using hv
      have hn₁ : need e.1 ≠ 0 := by
        simp [hstep e.1, smallIncident]
      have hn₂ : need e.2 ≠ 0 := by
        simp [hstep e.2, smallIncident]
      have htail (v : Fin n) : smallSpend need e v = smallDegree v (es.filter keep) := by
        unfold smallSpend
        rw [hstep]
        split <;> omega
      refine Or.inr ?_
      simp only [hn₁, hn₂, or_self, ite_false, List.mem_map]
      exact ⟨es.filter keep, ih (smallSpend need e) htail, rfl⟩

def smallOrderedPair {n : Nat} (u v : Fin n) : SmallEdge n :=
  if u ≤ v then (u, v) else (v, u)

def smallPairs {n : Nat} : List (Fin n) → List (SmallEdge n)
  | u :: v :: rest => smallOrderedPair u v :: smallPairs (v :: rest)
  | _ => []

def smallCycleOK {n : Nat} (u v : Fin n) (es : List (SmallEdge n))
    (cycle : List (Fin n)) : Bool :=
  decide (cycle.head? = some u ∧ cycle[1]? = some v ∧
    cycle.getLast? = some u ∧ cycle.length = n + 1 ∧ cycle.tail.Nodup) &&
  (smallPairs cycle).all es.contains

def smallCutOK {n : Nat} (u : Fin n) (es : List (SmallEdge n)) (part : List (Fin n)) : Bool :=
  part.contains u && (List.finRange n).any (fun v => !part.contains v) &&
    es.all (fun e => part.contains e.1 == part.contains e.2)

def smallWitnessCheck {n : Nat} (u v : Fin n)
    (fixed choices : List (SmallEdge n)) (need : Fin n → Nat)
    (cycles cuts : List (List (Fin n))) : Bool :=
  (smallCompletions choices need).all fun chosen =>
    let edges := fixed ++ chosen
    cuts.any (smallCutOK u edges) || cycles.any (smallCycleOK u v edges)

/-- Verify the cycle and cut witnesses for each endpoint-neighborhood pattern. -/
theorem checkedCubic4Both :
    smallWitnessCheck (0 : Fin 4) 1
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
      [(2, 3)]
      (fun v => 3 - smallDegree v [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)])
      [[0, 1, 2, 3, 0]]
      [] = true := by decide +kernel

theorem checkedCubic6Both :
    smallWitnessCheck (0 : Fin 6) 1
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
      [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
      (fun v => 3 - smallDegree v [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)])
      []
      [] = true := by decide +kernel

theorem checkedCubic6One :
    smallWitnessCheck (0 : Fin 6) 1
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)]
      [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
      (fun v => 3 - smallDegree v [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)])
      [[0, 1, 2, 5, 4, 3, 0]]
      [] = true := by decide +kernel

theorem checkedCubic6None :
    smallWitnessCheck (0 : Fin 6) 1
      [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
      [(2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5)]
      (fun v => 3 - smallDegree v [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
      [[0, 1, 4, 2, 5, 3, 0], [0, 1, 4, 5, 2, 3, 0], [0, 1, 4, 5, 3, 2, 0]]
      [] = true := by decide +kernel

theorem checkedCubic8Both :
    smallWitnessCheck (0 : Fin 8) 1
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
      [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
      (fun v => 3 - smallDegree v [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)])
      [[0, 1, 2, 4, 5, 6, 7, 3, 0],
       [0, 1, 2, 4, 5, 7, 6, 3, 0],
       [0, 1, 2, 4, 6, 7, 5, 3, 0],
       [0, 1, 2, 5, 4, 6, 7, 3, 0],
       [0, 1, 2, 5, 4, 7, 6, 3, 0],
       [0, 1, 2, 5, 6, 7, 4, 3, 0],
       [0, 1, 2, 6, 4, 5, 7, 3, 0],
       [0, 1, 2, 6, 4, 7, 5, 3, 0],
       [0, 1, 2, 6, 5, 7, 4, 3, 0],
       [0, 1, 2, 7, 4, 5, 6, 3, 0],
       [0, 1, 2, 7, 4, 6, 5, 3, 0],
       [0, 1, 2, 7, 5, 6, 4, 3, 0]]
      [[0, 1, 2, 3]] = true := by decide +kernel

theorem checkedCubic8One :
    smallWitnessCheck (0 : Fin 8) 1
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)]
      [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
      (fun v => 3 - smallDegree v [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4)])
      [[0, 1, 2, 5, 6, 4, 7, 3, 0],
       [0, 1, 2, 6, 5, 4, 7, 3, 0],
       [0, 1, 2, 7, 5, 4, 6, 3, 0],
       [0, 1, 2, 4, 5, 6, 7, 3, 0],
       [0, 1, 2, 4, 6, 5, 7, 3, 0],
       [0, 1, 2, 4, 7, 5, 6, 3, 0],
       [0, 1, 2, 5, 4, 6, 7, 3, 0],
       [0, 1, 2, 5, 4, 7, 6, 3, 0],
       [0, 1, 2, 5, 6, 7, 4, 3, 0],
       [0, 1, 2, 5, 7, 4, 6, 3, 0],
       [0, 1, 2, 5, 7, 6, 4, 3, 0],
       [0, 1, 2, 6, 4, 5, 7, 3, 0],
       [0, 1, 2, 6, 4, 7, 5, 3, 0],
       [0, 1, 2, 6, 5, 7, 4, 3, 0],
       [0, 1, 2, 6, 7, 4, 5, 3, 0],
       [0, 1, 2, 6, 7, 5, 4, 3, 0],
       [0, 1, 2, 7, 4, 5, 6, 3, 0],
       [0, 1, 2, 7, 4, 6, 5, 3, 0],
       [0, 1, 2, 7, 5, 6, 4, 3, 0],
       [0, 1, 2, 7, 6, 4, 5, 3, 0],
       [0, 1, 2, 7, 6, 5, 4, 3, 0],
       [0, 1, 4, 5, 6, 7, 3, 2, 0],
       [0, 1, 4, 5, 7, 6, 3, 2, 0],
       [0, 1, 4, 6, 7, 5, 3, 2, 0]]
      [] = true := by decide +kernel

theorem checkedCubic8None :
    smallWitnessCheck (0 : Fin 8) 1
      [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]
      [(2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7), (6, 7)]
      (fun v => 3 - smallDegree v [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)])
      [[0, 1, 4, 2, 6, 5, 7, 3, 0],
       [0, 1, 4, 2, 6, 7, 5, 3, 0],
       [0, 1, 4, 2, 7, 5, 6, 3, 0],
       [0, 1, 4, 2, 7, 6, 5, 3, 0],
       [0, 1, 4, 3, 6, 7, 5, 2, 0],
       [0, 1, 4, 3, 7, 6, 5, 2, 0],
       [0, 1, 4, 5, 6, 2, 7, 3, 0],
       [0, 1, 4, 5, 6, 7, 2, 3, 0],
       [0, 1, 4, 5, 7, 2, 6, 3, 0],
       [0, 1, 4, 5, 7, 6, 2, 3, 0],
       [0, 1, 4, 6, 2, 5, 7, 3, 0],
       [0, 1, 4, 6, 2, 7, 5, 3, 0],
       [0, 1, 4, 6, 5, 7, 2, 3, 0],
       [0, 1, 4, 6, 5, 7, 3, 2, 0],
       [0, 1, 4, 7, 2, 5, 6, 3, 0],
       [0, 1, 4, 7, 2, 6, 5, 3, 0],
       [0, 1, 4, 2, 5, 6, 7, 3, 0],
       [0, 1, 4, 2, 5, 7, 6, 3, 0],
       [0, 1, 4, 3, 6, 5, 7, 2, 0],
       [0, 1, 4, 3, 7, 5, 6, 2, 0],
       [0, 1, 4, 5, 2, 6, 7, 3, 0],
       [0, 1, 4, 5, 2, 7, 6, 3, 0],
       [0, 1, 4, 5, 3, 6, 7, 2, 0],
       [0, 1, 4, 5, 3, 7, 6, 2, 0],
       [0, 1, 4, 5, 6, 3, 7, 2, 0],
       [0, 1, 4, 5, 6, 7, 3, 2, 0],
       [0, 1, 4, 5, 7, 3, 6, 2, 0],
       [0, 1, 4, 5, 7, 6, 3, 2, 0],
       [0, 1, 4, 6, 3, 5, 7, 2, 0],
       [0, 1, 4, 6, 7, 2, 5, 3, 0],
       [0, 1, 4, 6, 7, 3, 5, 2, 0],
       [0, 1, 4, 6, 7, 5, 2, 3, 0],
       [0, 1, 4, 6, 7, 5, 3, 2, 0],
       [0, 1, 4, 7, 3, 5, 6, 2, 0],
       [0, 1, 4, 7, 5, 6, 2, 3, 0],
       [0, 1, 4, 7, 5, 6, 3, 2, 0],
       [0, 1, 4, 7, 6, 5, 2, 3, 0],
       [0, 1, 4, 7, 6, 5, 3, 2, 0]]
      [] = true := by decide +kernel

theorem smallOrderedPair_adj {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (h : G.Adj (smallOrderedPair u v).1 (smallOrderedPair u v).2) : G.Adj u v := by
  unfold smallOrderedPair at h
  split at h
  · exact h
  · exact h.symm

theorem smallPairs_chain {n : Nat} {G : SimpleGraph (Fin n)} (c : List (Fin n))
    (h : ∀ e ∈ smallPairs c, G.Adj e.1 e.2) : c.IsChain G.Adj := by
  induction c using smallPairs.induct with
  | case1 u v rest ih =>
    refine List.IsChain.cons_cons (smallOrderedPair_adj (h _ ?_)) (ih ?_)
    · simp [smallPairs]
    · intro e he
      exact h e (by simp only [smallPairs, List.mem_cons]; exact Or.inr he)
  | case2 l hl =>
    cases l with
    | nil => exact List.IsChain.nil
    | cons u l =>
      cases l with
      | nil => exact List.IsChain.singleton u
      | cons v l => exact False.elim (hl u v l rfl)

theorem smallCycleOK_sound {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hn : 3 ≤ n) (es : List (SmallEdge n)) (c : List (Fin n))
    (ha : ∀ e ∈ es, G.Adj e.1 e.2) (h : smallCycleOK u v es c = true) :
    ∃ p : G.Walk u u, p.IsHamiltonianCycle ∧ s(u, v) ∈ p.edges := by
  unfold smallCycleOK at h
  rcases Bool.and_eq_true_iff.mp h with ⟨hshape, hpairs⟩
  obtain ⟨hhead, hsecond, hlast, hlen, hnodup⟩ := of_decide_eq_true hshape
  have hchain : c.IsChain G.Adj :=
    smallPairs_chain c (fun e he => ha e (List.contains_iff_mem.mp (List.all_eq_true.mp hpairs e he)))
  have hne : c ≠ [] := by
    intro he
    simp [he] at hhead
  have hstart : c.head hne = u := by
    simpa [List.head?_eq_some_head hne] using hhead
  have hfinish : c.getLast hne = u := by
    simpa [List.getLast?_eq_some_getLast hne] using hlast
  let p := (Walk.ofSupport c hne hchain).copy hstart hfinish
  have hs : p.support = c := by simp [p]
  have hp : p.length = n := by
    have h := p.length_support
    rw [hs, hlen] at h
    omega
  have hpne : ¬ p.Nil := by
    intro hnil
    have hzero := hnil.length_eq_zero
    omega
  refine ⟨p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simpa using hp⟩, ?_⟩
  · refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, by simpa only [hp] using hn⟩
    rw [Walk.isPath_def, p.support_tail_of_not_nil hpne, hs]
    exact hnodup
  · rw [Walk.edges_eq_zipWith_support, hs]
    cases c with
    | nil => simp at hhead
    | cons a after =>
      cases after with
      | nil => simp at hsecond
      | cons b rest =>
        simp at hhead hsecond
        simp [hhead, hsecond]

theorem smallWalk_constant_on_partition {V : Type} {G : SimpleGraph V}
    (label : V → Bool) (h : ∀ a b, G.Adj a b → label a = label b)
    {u v : V} (p : G.Walk u v) : label u = label v := by
  induction p with
  | nil => rfl
  | cons e p ih => exact (h _ _ e).trans ih

theorem smallCutOK_sound {n : Nat} {G : SimpleGraph (Fin n)} {u : Fin n}
    (es : List (SmallEdge n)) (part : List (Fin n))
    (hedges : ∀ a b, G.Adj a b → smallOrderedPair a b ∈ es)
    (h : smallCutOK u es part = true) : ¬ G.Connected := by
  intro hconn
  unfold smallCutOK at h
  obtain ⟨hside, hclosed⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hu, hv⟩ := Bool.and_eq_true_iff.mp hside
  obtain ⟨v, _, hv⟩ := List.any_eq_true.mp hv
  have hstep (a b : Fin n) (ha : G.Adj a b) : part.contains a = part.contains b := by
    have hpart := beq_iff_eq.mp (List.all_eq_true.mp hclosed _ (hedges a b ha))
    unfold smallOrderedPair at hpart
    split at hpart
    · exact hpart
    · exact hpart.symm
  obtain ⟨p⟩ := hconn u v
  have hh := smallWalk_constant_on_partition part.contains hstep p
  simp_all

theorem smallWitnessCheck_sound {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hn : 3 ≤ n) (hconn : G.Connected)
    (fixed choices : List (SmallEdge n)) (need : Fin n → Nat)
    (cycles cuts : List (List (Fin n))) (keep : SmallEdge n → Bool)
    (hneed : ∀ w, need w = smallDegree w (choices.filter keep))
    (ha : ∀ e ∈ fixed ++ choices.filter keep, G.Adj e.1 e.2)
    (he : ∀ a b, G.Adj a b → smallOrderedPair a b ∈ fixed ++ choices.filter keep)
    (hc : smallWitnessCheck u v fixed choices need cycles cuts = true) :
    ∃ p : G.Walk u u, p.IsHamiltonianCycle ∧ s(u, v) ∈ p.edges := by
  unfold smallWitnessCheck at hc
  have h := List.all_eq_true.mp hc _ (smallCompletions_complete choices keep need hneed)
  rcases Bool.or_eq_true_iff.mp h with hcut | hcycle
  · obtain ⟨part, _, hpart⟩ := List.any_eq_true.mp hcut
    exact (smallCutOK_sound _ part he hpart hconn).elim
  · obtain ⟨cycle, _, hcycle⟩ := List.any_eq_true.mp hcycle
    exact smallCycleOK_sound hn _ cycle ha hcycle

theorem smallOrderedPair_injective {n : Nat} (v : Fin n) :
    Function.Injective (smallOrderedPair v) := by
  intro a b h
  unfold smallOrderedPair at h
  split at h <;> split at h <;> simp_all

theorem smallDegree_eq_graphDegree {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) (es : List (SmallEdge n))
    (hnd : es.Nodup) (hord : ∀ e ∈ es, e.1 < e.2)
    (hmem : ∀ u w, smallOrderedPair u w ∈ es ↔ G.Adj u w) :
    smallDegree v es = G.degree v := by
  classical
  let f : Fin n ↪ SmallEdge n := ⟨smallOrderedPair v, smallOrderedPair_injective v⟩
  have hset : (es.filter (smallIncident v)).toFinset = (G.neighborFinset v).map f := by
    ext e
    constructor
    · intro he
      obtain ⟨hem, hi⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
      have hlt := hord e hem
      obtain ⟨a, b⟩ := e
      simp only [smallIncident, Bool.or_eq_true, beq_iff_eq] at hi
      rcases hi with h | h
      · subst a
        have hf : f b = (v, b) := by simp [f, smallOrderedPair, Fin.le_of_lt hlt]
        exact Finset.mem_map.mpr ⟨b, (G.mem_neighborFinset v b).mpr ((hmem v b).mp (by change f _ ∈ es; rwa [hf])), hf⟩
      · subst b
        have hf : f a = (a, v) := by simp [f, smallOrderedPair, Fin.not_le.mpr hlt]
        exact Finset.mem_map.mpr ⟨a, (G.mem_neighborFinset v a).mpr ((hmem v a).mp (by change f _ ∈ es; rwa [hf])), hf⟩
    · intro he
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp he
      refine List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(hmem v w).mpr ((G.mem_neighborFinset v w).mp hw), ?_⟩)
      dsimp [f, smallOrderedPair]
      split <;> simp [smallIncident]
  rw [smallDegree, ← List.toFinset_card_of_nodup (hnd.filter _), hset,
    Finset.card_map, card_neighborFinset_eq_degree]

def smallSkeletonRow {n : Nat} (u v a b : Fin n) (first second : List (Fin n))
    (fixed choices : List (SmallEdge n)) : Bool :=
  if a < b then
    if a = u then (fixed.contains (a,b) == first.contains b) && !choices.contains (a,b)
    else if a = v then (fixed.contains (a,b) == second.contains b) && !choices.contains (a,b)
    else !fixed.contains (a,b) && choices.contains (a,b)
  else true

def smallGraphSkeleton {n : Nat} (u v : Fin n)
    (first second : List (Fin n)) (fixed choices : List (SmallEdge n)) : Prop :=
  (fixed ++ choices).Nodup ∧
    (fixed ++ choices).all (fun e => decide (e.1 < e.2)) = true ∧
    (List.finRange n).all (fun a => (List.finRange n).all fun b =>
      smallSkeletonRow u v a b first second fixed choices) = true

instance {n : Nat} (u v : Fin n) (first second : List (Fin n))
    (fixed choices : List (SmallEdge n)) :
    Decidable (smallGraphSkeleton u v first second fixed choices) := by
  unfold smallGraphSkeleton
  infer_instance

theorem smallCase_sound {n : Nat} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (hn : 3 ≤ n) (hconn : G.Connected) [DecidableRel G.Adj] (hG : ∀ w, G.degree w = 3)
    (first second : List (Fin n)) (fixed choices : List (SmallEdge n))
    (cycles cuts : List (List (Fin n)))
    (hu : ∀ b, G.Adj u b ↔ b ∈ first) (hv : ∀ b, G.Adj v b ↔ b ∈ second)
    (hshape : smallGraphSkeleton u v first second fixed choices)
    (hc : smallWitnessCheck u v fixed choices (fun w => 3 - smallDegree w fixed) cycles cuts = true) :
    ∃ p : G.Walk u u, p.IsHamiltonianCycle ∧ s(u, v) ∈ p.edges := by
  let keep : SmallEdge n → Bool := fun e => decide (G.Adj e.1 e.2)
  let es := fixed ++ choices.filter keep
  obtain ⟨hnd, hordered, hshape⟩ := hshape
  have hsub : es.Sublist (fixed ++ choices) := List.filter_sublist.append_left fixed
  have hord (e : SmallEdge n) (h : e ∈ es) : e.1 < e.2 := of_decide_eq_true (List.all_eq_true.mp hordered e (hsub.subset h))
  have hadj_sorted (a b : Fin n) (hlt : a < b) : (a,b) ∈ es ↔ G.Adj a b := by
    have hs := List.all_eq_true.mp (List.all_eq_true.mp hshape a (List.mem_finRange _)) b
        (List.mem_finRange _)
    unfold es
    rw [List.mem_append, List.mem_filter]
    change (a,b) ∈ fixed ∨ ((a,b) ∈ choices ∧ decide (G.Adj a b) = true) ↔ _
    rw [decide_eq_true_eq]
    by_cases hau : a = u
    · simp only [smallSkeletonRow, ite_eq_left hlt, ite_eq_left hau, Bool.and_eq_true, beq_iff_eq] at hs
      have hmem : (a,b) ∈ fixed ↔ b ∈ first := by
        simpa only [List.contains_iff_mem] using
          (show fixed.contains (a,b) = true ↔ first.contains b = true by rw [hs.1])
      rw [hmem, hau, hu]
      simp
    by_cases hav : a = v
    · simp only [smallSkeletonRow, ite_eq_left hlt, ite_eq_right hau, ite_eq_left hav, Bool.and_eq_true,
        beq_iff_eq] at hs
      have hmem : (a,b) ∈ fixed ↔ b ∈ second := by
        simpa only [List.contains_iff_mem] using
          (show fixed.contains (a,b) = true ↔ second.contains b = true by rw [hs.1])
      rw [hmem, hav, hv]
      simp
    simp only [smallSkeletonRow, ite_eq_left hlt, ite_eq_right hau, ite_eq_right hav, Bool.and_eq_true,
      ] at hs
    have hmiss : (a,b) ∉ fixed := by
      intro hm
      have hh := List.contains_iff_mem.mpr hm
      rw [hh] at hs
      simpa using hs.1
    simp [hmiss, List.contains_iff_mem.mp hs.2]
  have hadj (a b : Fin n) : smallOrderedPair a b ∈ es ↔ G.Adj a b := by
    obtain h | rfl | h := lt_trichotomy a b
    · simpa [smallOrderedPair, h.le] using hadj_sorted a b h
    · have ha : ¬ G.Adj a a := G.irrefl
      simp only [smallOrderedPair, le_refl, ite_true, ha, iff_false]
      exact fun hm => lt_irrefl _ (hord _ hm)
    · simpa [smallOrderedPair, not_le_of_gt h, adj_comm] using hadj_sorted b a h
  have hneed (w : Fin n) : 3 - smallDegree w fixed = smallDegree w (choices.filter keep) := by
    have h := smallDegree_eq_graphDegree G w es (hnd.sublist hsub) hord hadj
    rw [hG] at h
    change smallDegree w (fixed ++ choices.filter keep) = 3 at h
    simp only [smallDegree, List.filter_append, List.length_append] at h ⊢
    omega
  exact smallWitnessCheck_sound hn hconn fixed choices _ cycles cuts keep hneed
    (fun e he => (hadj_sorted _ _ (hord e he)).mp he)
    (fun a b => (hadj a b).mpr) hc

theorem smallPairContains {V : Type} [DecidableEq V]
    (S : Finset V) (hS : S.card = 2) {a : V} (ha : a ∈ S) :
    ∃ b, a ≠ b ∧ S = {a, b} := by
  obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp hS
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨c, hbc, rfl⟩
  · exact ⟨b, hbc.symm, by ext; simp [or_comm]⟩

theorem smallOrderNeighborPairs {V : Type} [DecidableEq V] (u v : V) (A B : Finset V)
    (huv : u ≠ v) (hA : A.card = 2) (hB : B.card = 2)
    (huA : u ∉ A) (hvA : v ∉ A) (huB : u ∉ B) (hvB : v ∉ B) :
    (∃ a b, [u,v,a,b].Nodup ∧ A = {a,b} ∧ B = {a,b}) ∨
    (∃ a b c, [u,v,a,b,c].Nodup ∧ A = {a,b} ∧ B = {a,c}) ∨
    (∃ a b c d, [u,v,a,b,c,d].Nodup ∧ A = {a,b} ∧ B = {c,d}) := by
  classical
  by_cases hEq : A = B
  · obtain ⟨a,b,hab,ha⟩ := Finset.card_eq_two.mp hA
    refine Or.inl ⟨a,b,?_,ha,hEq.symm.trans ha⟩
    subst A
    simp_all
  by_cases hdisj : Disjoint A B
  · obtain ⟨a,b,hab,ha⟩ := Finset.card_eq_two.mp hA
    obtain ⟨c,d,hcd,hb⟩ := Finset.card_eq_two.mp hB
    refine Or.inr (Or.inr ⟨a,b,c,d,?_,ha,hb⟩)
    subst A
    subst B
    have hcross : ∀ x ∈ ({a,b} : Finset V), ∀ y ∈ ({c,d} : Finset V), x ≠ y := by
      intro x hx y hy he
      exact (Finset.disjoint_left.mp hdisj hx) (he ▸ hy)
    have hac := hcross a (by simp) c (by simp)
    have had := hcross a (by simp) d (by simp)
    have hbc := hcross b (by simp) c (by simp)
    have hbd := hcross b (by simp) d (by simp)
    simp_all
  obtain ⟨a, ha, hb⟩ := Finset.not_disjoint_iff.mp hdisj
  obtain ⟨b,hab,hpa⟩ := smallPairContains A hA ha
  obtain ⟨c,hac,hpb⟩ := smallPairContains B hB hb
  have hbc : b ≠ c := by
    intro he
    exact hEq (hpa.trans (he ▸ hpb.symm))
  refine Or.inr (Or.inl ⟨a,b,c,?_,hpa,hpb⟩)
  subst A
  subst B
  simp_all

theorem smallExtendList {n : Nat} (ordered : List (Fin n)) (h : ordered.Nodup) :
    ∃ bound : ordered.length ≤ n, ∃ e : Equiv.Perm (Fin n),
      ∀ i : Fin ordered.length, e (Fin.castLE bound i) = ordered.get i := by
  have hinj := List.nodup_iff_injective_get.mp h
  have hcard : ordered.length ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ordered.get hinj
  exact ⟨hcard, Equiv.Perm.exists_extending_pair _ _ (Fin.castLE_injective hcard) hinj⟩

theorem smallRemainingNeighbors {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u v : Fin n) (ha : G.Adj u v) (hd : G.degree u = 3) :
    (G.neighborFinset u |>.erase v).card = 2 ∧
    (u ∉ (G.neighborFinset u |>.erase v)) ∧
    (v ∉ (G.neighborFinset u |>.erase v)) ∧
    ∀ w, G.Adj u w ↔ w = v ∨ w ∈ (G.neighborFinset u |>.erase v) := by
  refine ⟨?_, ?_, by simp, ?_⟩
  · rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).mpr ha), card_neighborFinset_eq_degree, hd]
  · simp
  · intro w
    rw [Finset.mem_erase, G.mem_neighborFinset]
    by_cases hw : w = v
    · simpa [hw] using ha
    · simp [hw]

theorem smallCheckRelabel {n : Nat} [NeZero n] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (e : Equiv.Perm (Fin n)) (c : G.Connected)
    (hdeg : ∀ w, G.degree w = 3) {u v : Fin n} (hu : e 0 = u) (hv : e 1 = v)
    (first second : List (Fin n))
    (hfirst : ∀ b, G.Adj u b ↔ b ∈ first.map e)
    (hsecond : ∀ b, G.Adj v b ↔ b ∈ second.map e)
    (hcheck : ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj], H.Connected →
      (∀ w, H.degree w = 3) →
      (∀ b, H.Adj 0 b ↔ b ∈ first) →
      (∀ b, H.Adj 1 b ↔ b ∈ second) →
      ∃ p : H.Walk 0 0, p.IsHamiltonianCycle ∧ s(0, (1 : Fin n)) ∈ p.edges) :
    ∃ p : G.Walk u u, p.IsHamiltonianCycle ∧ s(u, v) ∈ p.edges := by
  let H := G.comap e
  let E := Iso.comap e G
  let _ : DecidableRel H.Adj := Classical.decRel _
  have hconn : H.Connected := E.connected_iff.mpr c
  have hd (w : Fin n) : H.degree w = 3 := by
    have hh : G.neighborSet (E.toEmbedding w) ⊆ Set.range E.toEmbedding := fun z _ =>
      ⟨e.symm z, by change e (e.symm z) = z; simp⟩
    exact (E.toEmbedding.degree_eq_of_neighborSet_subset_range hh).symm.trans (hdeg _)
  have hfirst' (b : Fin n) : H.Adj 0 b ↔ b ∈ first := by
    change G.Adj (e 0) (e b) ↔ _
    simp [hu, hfirst, List.mem_map, e.injective.eq_iff]
  have hsecond' (b : Fin n) : H.Adj 1 b ↔ b ∈ second := by
    change G.Adj (e 1) (e b) ↔ _
    simp [hv, hsecond, List.mem_map, e.injective.eq_iff]
  obtain ⟨p,hp,hm⟩ := hcheck H hconn hd hfirst' hsecond'
  have hh := hp.map (f := E.toHom) E.toEquiv.bijective
  have he : s(e 0, e 1) ∈ (p.map E.toHom).edges := by
    rw [Walk.edges_map]
    exact List.mem_map.mpr ⟨_, hm, rfl⟩
  have mapped : ∃ q : G.Walk (e 0) (e 0),
      q.IsHamiltonianCycle ∧ s(e 0, e 1) ∈ q.edges := ⟨_, hh, he⟩
  rw [hu, hv] at mapped
  exact mapped

theorem smallNormalized4Both (G : SimpleGraph (Fin 4))
    [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ w, G.degree w = 3)
    (h₀ : ∀ b, G.Adj 0 b ↔ b ∈ ([1, 2, 3] : List (Fin 4)))
    (h₁ : ∀ b, G.Adj 1 b ↔ b ∈ ([0, 2, 3] : List (Fin 4))) :
    ∃ p : G.Walk 0 0, p.IsHamiltonianCycle ∧ s(0, (1 : Fin 4)) ∈ p.edges :=
  smallCase_sound (by decide) hc hd [1, 2, 3] [0, 2, 3] _ _ _ _
    h₀ h₁ (by decide +kernel) checkedCubic4Both
theorem smallNormalized6Both (G : SimpleGraph (Fin 6))
    [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ w, G.degree w = 3)
    (h₀ : ∀ b, G.Adj 0 b ↔ b ∈ ([1, 2, 3] : List (Fin 6)))
    (h₁ : ∀ b, G.Adj 1 b ↔ b ∈ ([0, 2, 3] : List (Fin 6))) :
    ∃ p : G.Walk 0 0, p.IsHamiltonianCycle ∧ s(0, (1 : Fin 6)) ∈ p.edges :=
  smallCase_sound (by decide) hc hd [1, 2, 3] [0, 2, 3] _ _ _ _
    h₀ h₁ (by decide +kernel) checkedCubic6Both
theorem smallNormalized6One (G : SimpleGraph (Fin 6))
    [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ w, G.degree w = 3)
    (h₀ : ∀ b, G.Adj 0 b ↔ b ∈ ([1, 2, 3] : List (Fin 6)))
    (h₁ : ∀ b, G.Adj 1 b ↔ b ∈ ([0, 2, 4] : List (Fin 6))) :
    ∃ p : G.Walk 0 0, p.IsHamiltonianCycle ∧ s(0, (1 : Fin 6)) ∈ p.edges :=
  smallCase_sound (by decide) hc hd [1, 2, 3] [0, 2, 4] _ _ _ _
    h₀ h₁ (by decide +kernel) checkedCubic6One
theorem smallNormalized6None (G : SimpleGraph (Fin 6))
    [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ w, G.degree w = 3)
    (h₀ : ∀ b, G.Adj 0 b ↔ b ∈ ([1, 2, 3] : List (Fin 6)))
    (h₁ : ∀ b, G.Adj 1 b ↔ b ∈ ([0, 4, 5] : List (Fin 6))) :
    ∃ p : G.Walk 0 0, p.IsHamiltonianCycle ∧ s(0, (1 : Fin 6)) ∈ p.edges :=
  smallCase_sound (by decide) hc hd [1, 2, 3] [0, 4, 5] _ _ _ _
    h₀ h₁ (by decide +kernel) checkedCubic6None
theorem smallNormalized8Both (G : SimpleGraph (Fin 8))
    [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ w, G.degree w = 3)
    (h₀ : ∀ b, G.Adj 0 b ↔ b ∈ ([1, 2, 3] : List (Fin 8)))
    (h₁ : ∀ b, G.Adj 1 b ↔ b ∈ ([0, 2, 3] : List (Fin 8))) :
    ∃ p : G.Walk 0 0, p.IsHamiltonianCycle ∧ s(0, (1 : Fin 8)) ∈ p.edges :=
  smallCase_sound (by decide) hc hd [1, 2, 3] [0, 2, 3] _ _ _ _
    h₀ h₁ (by decide +kernel) checkedCubic8Both
theorem smallNormalized8One (G : SimpleGraph (Fin 8))
    [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ w, G.degree w = 3)
    (h₀ : ∀ b, G.Adj 0 b ↔ b ∈ ([1, 2, 3] : List (Fin 8)))
    (h₁ : ∀ b, G.Adj 1 b ↔ b ∈ ([0, 2, 4] : List (Fin 8))) :
    ∃ p : G.Walk 0 0, p.IsHamiltonianCycle ∧ s(0, (1 : Fin 8)) ∈ p.edges :=
  smallCase_sound (by decide) hc hd [1, 2, 3] [0, 2, 4] _ _ _ _
    h₀ h₁ (by decide +kernel) checkedCubic8One
theorem smallNormalized8None (G : SimpleGraph (Fin 8))
    [DecidableRel G.Adj] (hc : G.Connected) (hd : ∀ w, G.degree w = 3)
    (h₀ : ∀ b, G.Adj 0 b ↔ b ∈ ([1, 2, 3] : List (Fin 8)))
    (h₁ : ∀ b, G.Adj 1 b ↔ b ∈ ([0, 4, 5] : List (Fin 8))) :
    ∃ p : G.Walk 0 0, p.IsHamiltonianCycle ∧ s(0, (1 : Fin 8)) ∈ p.edges :=
  smallCase_sound (by decide) hc hd [1, 2, 3] [0, 4, 5] _ _ _ _
    h₀ h₁ (by decide +kernel) checkedCubic8None
theorem smallCubic4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ w, G.degree w = 3) {u v : Fin 4} (ha : G.Adj u v) :
    ∃ p : G.Walk u u, p.IsHamiltonianCycle ∧ s(u, v) ∈ p.edges := by
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  obtain ⟨hAc, huA, hvA, hAm⟩ := smallRemainingNeighbors G u v ha (hd u)
  obtain ⟨hBc, hvB, huB, hBm⟩ := smallRemainingNeighbors G v u ha.symm (hd v)
  rcases smallOrderNeighborPairs u v A B ha.ne hAc hBc huA hvA huB hvB with
    ⟨a,b,hnd,hA,hB⟩ | ⟨a,b,c,hnd,hA,hB⟩ | ⟨a,b,c,d,hnd,hA,hB⟩
  · obtain ⟨bound,e,he⟩ := smallExtendList [u,v,a,b] hnd
    have he0 : e 0 = u := he ⟨0, by simp⟩
    have he1 : e 1 = v := he ⟨1, by simp⟩
    have he2 : e 2 = a := he ⟨2, by simp⟩
    have he3 : e 3 = b := he ⟨3, by simp⟩
    refine smallCheckRelabel G e hc hd he0 he1 [1, 2, 3] [0, 2, 3] ?_ ?_ smallNormalized4Both
    · intro w
      simpa [he1, he2, he3, hA, A] using hAm w
    · intro w
      simpa [he0, he2, he3, hB, B] using hBm w
  · obtain ⟨bound,e,he⟩ := smallExtendList [u,v,a,b,c] hnd
    simp at bound
  · obtain ⟨bound,e,he⟩ := smallExtendList [u,v,a,b,c,d] hnd
    simp at bound
theorem smallCubic6 (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ w, G.degree w = 3) {u v : Fin 6} (ha : G.Adj u v) :
    ∃ p : G.Walk u u, p.IsHamiltonianCycle ∧ s(u, v) ∈ p.edges := by
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  obtain ⟨hAc, huA, hvA, hAm⟩ := smallRemainingNeighbors G u v ha (hd u)
  obtain ⟨hBc, hvB, huB, hBm⟩ := smallRemainingNeighbors G v u ha.symm (hd v)
  rcases smallOrderNeighborPairs u v A B ha.ne hAc hBc huA hvA huB hvB with
    ⟨a,b,hnd,hA,hB⟩ | ⟨a,b,c,hnd,hA,hB⟩ | ⟨a,b,c,d,hnd,hA,hB⟩
  · obtain ⟨bound,e,he⟩ := smallExtendList [u,v,a,b] hnd
    have he0 : e 0 = u := he ⟨0, by simp⟩
    have he1 : e 1 = v := he ⟨1, by simp⟩
    have he2 : e 2 = a := he ⟨2, by simp⟩
    have he3 : e 3 = b := he ⟨3, by simp⟩
    refine smallCheckRelabel G e hc hd he0 he1 [1, 2, 3] [0, 2, 3] ?_ ?_ smallNormalized6Both
    · intro w
      simpa [he1, he2, he3, hA, A] using hAm w
    · intro w
      simpa [he0, he2, he3, hB, B] using hBm w
  · obtain ⟨bound,e,he⟩ := smallExtendList [u,v,a,b,c] hnd
    have he0 : e 0 = u := he ⟨0, by simp⟩
    have he1 : e 1 = v := he ⟨1, by simp⟩
    have he2 : e 2 = a := he ⟨2, by simp⟩
    have he3 : e 3 = b := he ⟨3, by simp⟩
    have he4 : e 4 = c := he ⟨4, by simp⟩
    refine smallCheckRelabel G e hc hd he0 he1 [1, 2, 3] [0, 2, 4] ?_ ?_ smallNormalized6One
    · intro w
      simpa [he1, he2, he3, hA, A] using hAm w
    · intro w
      simpa [he0, he2, he4, hB, B] using hBm w
  · obtain ⟨bound,e,he⟩ := smallExtendList [u,v,a,b,c,d] hnd
    have he0 : e 0 = u := he ⟨0, by simp⟩
    have he1 : e 1 = v := he ⟨1, by simp⟩
    have he2 : e 2 = a := he ⟨2, by simp⟩
    have he3 : e 3 = b := he ⟨3, by simp⟩
    have he4 : e 4 = c := he ⟨4, by simp⟩
    have he5 : e 5 = d := he ⟨5, by simp⟩
    refine smallCheckRelabel G e hc hd he0 he1 [1, 2, 3] [0, 4, 5] ?_ ?_ smallNormalized6None
    · intro w
      simpa [he1, he2, he3, hA, A] using hAm w
    · intro w
      simpa [he0, he4, he5, hB, B] using hBm w
theorem smallCubic8 (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (hc : G.Connected) (hd : ∀ w, G.degree w = 3) {u v : Fin 8} (ha : G.Adj u v) :
    ∃ p : G.Walk u u, p.IsHamiltonianCycle ∧ s(u, v) ∈ p.edges := by
  let A := (G.neighborFinset u).erase v
  let B := (G.neighborFinset v).erase u
  obtain ⟨hAc, huA, hvA, hAm⟩ := smallRemainingNeighbors G u v ha (hd u)
  obtain ⟨hBc, hvB, huB, hBm⟩ := smallRemainingNeighbors G v u ha.symm (hd v)
  rcases smallOrderNeighborPairs u v A B ha.ne hAc hBc huA hvA huB hvB with
    ⟨a,b,hnd,hA,hB⟩ | ⟨a,b,c,hnd,hA,hB⟩ | ⟨a,b,c,d,hnd,hA,hB⟩
  · obtain ⟨bound,e,he⟩ := smallExtendList [u,v,a,b] hnd
    have he0 : e 0 = u := he ⟨0, by simp⟩
    have he1 : e 1 = v := he ⟨1, by simp⟩
    have he2 : e 2 = a := he ⟨2, by simp⟩
    have he3 : e 3 = b := he ⟨3, by simp⟩
    refine smallCheckRelabel G e hc hd he0 he1 [1, 2, 3] [0, 2, 3] ?_ ?_ smallNormalized8Both
    · intro w
      simpa [he1, he2, he3, hA, A] using hAm w
    · intro w
      simpa [he0, he2, he3, hB, B] using hBm w
  · obtain ⟨bound,e,he⟩ := smallExtendList [u,v,a,b,c] hnd
    have he0 : e 0 = u := he ⟨0, by simp⟩
    have he1 : e 1 = v := he ⟨1, by simp⟩
    have he2 : e 2 = a := he ⟨2, by simp⟩
    have he3 : e 3 = b := he ⟨3, by simp⟩
    have he4 : e 4 = c := he ⟨4, by simp⟩
    refine smallCheckRelabel G e hc hd he0 he1 [1, 2, 3] [0, 2, 4] ?_ ?_ smallNormalized8One
    · intro w
      simpa [he1, he2, he3, hA, A] using hAm w
    · intro w
      simpa [he0, he2, he4, hB, B] using hBm w
  · obtain ⟨bound,e,he⟩ := smallExtendList [u,v,a,b,c,d] hnd
    have he0 : e 0 = u := he ⟨0, by simp⟩
    have he1 : e 1 = v := he ⟨1, by simp⟩
    have he2 : e 2 = a := he ⟨2, by simp⟩
    have he3 : e 3 = b := he ⟨3, by simp⟩
    have he4 : e 4 = c := he ⟨4, by simp⟩
    have he5 : e 5 = d := he ⟨5, by simp⟩
    refine smallCheckRelabel G e hc hd he0 he1 [1, 2, 3] [0, 4, 5] ?_ ?_ smallNormalized8None
    · intro w
      simpa [he1, he2, he3, hA, A] using hAm w
    · intro w
      simpa [he0, he4, he5, hB, B] using hBm w

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n G hn hc hconn _ f hf
  induction f using Sym2.inductionOn with
  | hf u v =>
    have hadj : G.Adj u v := G.mem_edgeSet.mp hf
    have hdeg (w : Fin n) : G.degree w = 3 := (G.ncard_neighborSet w).symm.trans (hc w)
    have hlo := G.degree_lt_card_verts u
    rw [hdeg, Fintype.card_fin] at hlo
    have hsum : n * 3 = 2 * G.edgeFinset.card := by
      simpa [hdeg, Nat.mul_comm] using G.sum_degrees_eq_twice_card_edges
    have hn' : n = 4 ∨ n = 6 ∨ n = 8 := by omega
    rcases hn' with rfl | rfl | rfl
    · exact ⟨u, smallCubic4 G hconn hdeg hadj⟩
    · exact ⟨u, smallCubic6 G hconn hdeg hadj⟩
    · exact ⟨u, smallCubic8 G hconn hdeg hadj⟩
