module

public import Snaq.Figures.Semidirected

/-! # Fig. 1: a network with two hybridizations, rooted and semidirected (`snaq:fig1`)

The main text: "For example, in Fig. 1 (center) `n = 7`, `h = 2`, `k₁ = 3` and `k₂ = 4`", and the
caption of Fig. 1: "Center: semi-directed network for the biological scenario just described.
Although the root location is unknown, its position is constrained by the direction of hybrid
edges (directed by arrows). For example, C, G or E cannot be outgroups."

* `Snaq.fig1Center`: the semidirected network drawn in the center of Fig. 1, on the nodes
  `Snaq.Fig1Node` and the edges `Snaq.Fig1Edge`.
* `Snaq.fig1`: the rooted network drawn on the left of Fig. 1, with its edge lengths `ℓ` (one for
  each edge of the semidirected network; the root splits the edge `pq` at distance `s` from `p`)
  and its inheritance probabilities `γ₁`, `γ₂`. Its taxa, its two cycles and their sizes:
  `Snaq.fig1_taxa`, `Snaq.fig1_cycles`, `Snaq.fig1_size`. Its semidirected network is the center of
  the figure (`Snaq.fig1_sdIso_center`).
* `Snaq.fig1RootA`, `Snaq.fig1RootB`, `Snaq.fig1RootE`, `Snaq.fig1RootG`: rooted networks with
  the root on the pendant edge of `A`, `B`, `E`, `G`, whose semidirected networks are that of
  `Snaq.fig1` (`Snaq.fig1_outgroup_A`, …): these taxa can be outgroups.
* `Snaq.fig1_not_outgroup_C`, `Snaq.fig1_not_outgroup_D`, `Snaq.fig1_not_outgroup_F`: no rooted
  network with the root on the pendant edge of `C`, `D` or `F` has the semidirected network of
  `Snaq.fig1`. The hybrid node `h₁` is the parent of the node `cd` where `C` and `D` meet, and
  `h₂` is the parent of `F`.
* `Snaq.fig1_canBeOutgroup_iff`: the taxa that can be outgroups are `A`, `B`, `E` and `G`.

In the figure as drawn, `C` cannot be an outgroup, as the caption says, but `G` and `E` can; `D`
and `F` cannot. -/

@[expose] public noncomputable section

namespace Snaq

open Phylogenetics Phylogenetics.RootedNetwork

local notation "PNet" => Phylogenetics.Net

/-! ### The semidirected network of Fig. 1 (center) -/

/-- The taxa of Fig. 1. -/
inductive Fig1Taxon
  | A | B | C | D | E | F | G
  deriving DecidableEq, Fintype

instance : Nontrivial Fig1Taxon := ⟨⟨.A, .B, by decide⟩⟩

open Fig1Taxon

/-- The nodes of the semidirected network of Fig. 1 (center): the leaves; `ab`, where `A` and `B`
meet; `s₁`, the tail of the hybrid edge `γ₁`, between `ab` and `w`; `w`, the tail of the hybrid
edge `1 - γ₁`; `h₁`, the hybrid node of these two edges; `cd`, where `C` and `D` meet, below `h₁`;
`p`, the node at the left end of the horizontal edge; `s₂`, on the pendant edge of `E`, the tail of
the hybrid edge `γ₂`; `q`, at the right end of the horizontal edge, where `G` attaches, the tail of
the hybrid edge `1 - γ₂`; `h₂`, the hybrid node of these two edges, the parent of `F`. -/
inductive Fig1Node
  | leaf (x : Fig1Taxon)
  | ab | s₁ | w | h₁ | cd | p | s₂ | q | h₂
  deriving DecidableEq, Fintype

/-- The edges of the semidirected network of Fig. 1 (center), named by their ends: the pendant
edges of the taxa, and the edges between internal nodes. The hybrid edges are `s₁h₁` (`γ₁`),
`wh₁` (`1 - γ₁`), `s₂h₂` (`γ₂`) and `qh₂` (`1 - γ₂`). -/
inductive Fig1Edge
  | pendant (x : Fig1Taxon)
  | s₁ab | ws₁ | s₁h₁ | wh₁ | h₁cd | pw | ps₂ | s₂h₂ | pq | qh₂
  deriving DecidableEq, Fintype

open Fig1Node Fig1Edge

/-- The ends of the edges of Fig. 1 (center), the hybrid edges from their tails. -/
def fig1Ends : Fig1Edge → Fig1Node × Fig1Node
  | .pendant .A => (ab, leaf A)
  | .pendant .B => (ab, leaf B)
  | .pendant .C => (cd, leaf C)
  | .pendant .D => (cd, leaf D)
  | .pendant .E => (s₂, leaf E)
  | .pendant .F => (h₂, leaf F)
  | .pendant .G => (q, leaf G)
  | s₁ab => (s₁, ab)
  | ws₁ => (w, s₁)
  | s₁h₁ => (s₁, h₁)
  | wh₁ => (w, h₁)
  | h₁cd => (h₁, cd)
  | pw => (p, w)
  | ps₂ => (p, s₂)
  | s₂h₂ => (s₂, h₂)
  | pq => (p, q)
  | qh₂ => (q, h₂)

/-- The hybrid edges of Fig. 1 (center). -/
def fig1Hybrid (e : Fig1Edge) : Prop := e = s₁h₁ ∨ e = wh₁ ∨ e = s₂h₂ ∨ e = qh₂

instance : DecidablePred fig1Hybrid := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- **The semidirected network of Fig. 1 (center).** -/
def fig1Center : SemidirectedNetwork Fig1Node Fig1Edge Fig1Taxon where
  graph := ⟨fun e => (fig1Ends e).1, fun e => (fig1Ends e).2⟩
  IsDirected := fig1Hybrid
  leaf := leaf

instance : DecidablePred fig1Center.IsDirected := inferInstanceAs (DecidablePred fig1Hybrid)

theorem fig1Center_noParallel : NoParallel fig1Center := by
  unfold NoParallel
  decide +kernel

/-! ### The rooted network of Fig. 1 (left) -/

/-- The part of Fig. 1 below `w`: the 3-cycle of the hybridization `γ₁`, with top node `w`, the
node `s₁` on one side (above the cherry `AB`), and the hybrid node `h₁` above the cherry `CD`. -/
def fig1W (γ₁ : ℝ) (ℓ : Fig1Edge → ℝ) : PNet Fig1Taxon :=
  .cycle γ₁ (.node (ℓ ws₁) (ℓ s₁ab) (.tree (ℓ (pendant A)) (.leaf A) (ℓ (pendant B)) (.leaf B))
      (.hyb (ℓ s₁h₁)))
    (.hyb (ℓ wh₁)) (ℓ h₁cd) (.tree (ℓ (pendant C)) (.leaf C) (ℓ (pendant D)) (.leaf D))

/-- **The rooted network of Fig. 1 (left)** (`snaq:fig1`), rooted as drawn: the root is on the edge
`pq` of the semidirected network, at distance `s` from `p`, and is the top node of the 4-cycle of
the hybridization `γ₂` (the root, `p`, `s₂`, `h₂`, `q`); `p` is the parent of `w`, below which is
the 3-cycle of the hybridization `γ₁` (`Snaq.fig1W`). The edge lengths are `ℓ e` for the edges `e`
of the semidirected network, the two edges at the root `s` and `ℓ pq - s`. -/
def fig1 (γ₁ γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) (s : ℝ) : PNet Fig1Taxon :=
  .cycle γ₂ (.node s (ℓ pw) (fig1W γ₁ ℓ) (.node (ℓ ps₂) (ℓ (pendant E)) (.leaf E) (.hyb (ℓ s₂h₂))))
    (.node (ℓ pq - s) (ℓ (pendant G)) (.leaf G) (.hyb (ℓ qh₂))) (ℓ (pendant F)) (.leaf F)

/-- The parameters of Fig. 1: inheritance probabilities in `(0, 1)` and positive edge lengths. -/
def Fig1Params (γ₁ γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) : Prop :=
  0 < γ₁ ∧ γ₁ < 1 ∧ 0 < γ₂ ∧ γ₂ < 1 ∧ ∀ e, 0 < ℓ e

/-- The parameters of `Snaq.fig1`: those of Fig. 1, and the root strictly inside the edge `pq`. -/
def Fig1Pos (γ₁ γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) (s : ℝ) : Prop :=
  Fig1Params γ₁ γ₂ ℓ ∧ 0 < s ∧ s < ℓ pq

section Params

variable {γ₁ γ₂ : ℝ} {ℓ : Fig1Edge → ℝ} {s : ℝ}

theorem fig1_leaves : (fig1 γ₁ γ₂ ℓ s).leaves = [A, B, C, D, E, G, F] := rfl

theorem fig1_wellFormed (hp : Fig1Pos γ₁ γ₂ ℓ s) : (fig1 γ₁ γ₂ ℓ s).WellFormed := by
  obtain ⟨⟨h₁, h₁', h₂, h₂', hℓ⟩, hs, hs'⟩ := hp
  refine ⟨?_, by rw [fig1_leaves]; decide⟩
  simp only [fig1, fig1W, Net.IsMetric, Side.IsMetric, Side.nodes, hℓ, sub_pos, hs, hs', h₁,
    h₁', h₂, h₂', and_self, ne_eq, reduceCtorEq, not_false_eq_true, true_or]

theorem fig1_two_le : 2 ≤ (fig1 γ₁ γ₂ ℓ s).leaves.length := by rw [fig1_leaves]; decide

theorem fig1_mem_leaves (x : Fig1Taxon) : x ∈ (fig1 γ₁ γ₂ ℓ s).leaves := by
  rw [fig1_leaves]
  cases x <;> decide

/-- The rooted network of Fig. 1 on its taxa. -/
abbrev fig1Rooted (hp : Fig1Pos γ₁ γ₂ ℓ s) :=
  netRooted (fig1 γ₁ γ₂ ℓ s) (fig1_wellFormed hp) fig1_two_le fig1_mem_leaves

/-- The semidirected network of `Snaq.fig1`. -/
abbrev fig1SD (hp : Fig1Pos γ₁ γ₂ ℓ s) :=
  semidirected (netRooted_isPhylogenetic (fig1_wellFormed hp) fig1_two_le fig1_mem_leaves)
    (netRooted_isBinary (fig1_wellFormed hp) fig1_two_le fig1_mem_leaves) inferInstance

end Params

/-! ### `n`, `h`, `k₁`, `k₂` -/

section Cycles

variable (γ₁ γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) (s : ℝ)

/-- The cycle of the hybridization `γ₁`, whose top node is `w`. -/
def fig1Cycle₁ : (fig1 γ₁ γ₂ ℓ s).Cycle where
  γ := γ₁
  side₁ := .node (ℓ ws₁) (ℓ s₁ab) (.tree (ℓ (pendant A)) (.leaf A) (ℓ (pendant B)) (.leaf B))
    (.hyb (ℓ s₁h₁))
  side₂ := .hyb (ℓ wh₁)
  ℓ := ℓ h₁cd
  below := .tree (ℓ (pendant C)) (.leaf C) (ℓ (pendant D)) (.leaf D)
  mem := by simp [fig1, fig1W, Net.subnets, Side.subnets]

/-- The cycle of the hybridization `γ₂`, whose top node is the root. -/
def fig1Cycle₂ : (fig1 γ₁ γ₂ ℓ s).Cycle where
  γ := γ₂
  side₁ := .node s (ℓ pw) (fig1W γ₁ ℓ) (.node (ℓ ps₂) (ℓ (pendant E)) (.leaf E) (.hyb (ℓ s₂h₂)))
  side₂ := .node (ℓ pq - s) (ℓ (pendant G)) (.leaf G) (.hyb (ℓ qh₂))
  ℓ := ℓ (pendant F)
  below := .leaf F
  mem := by simp [fig1, Net.subnets]

/-- **`n = 7`** (`snaq:fig1`): the taxa of Fig. 1 are its seven taxa. -/
theorem fig1_taxa : (fig1 γ₁ γ₂ ℓ s).taxa = Finset.univ ∧ (fig1 γ₁ γ₂ ℓ s).taxa.card = 7 :=
  ⟨by rw [Net.taxa, fig1_leaves]; decide, by rw [Net.taxa, fig1_leaves]; decide⟩

/-- **`h = 2`** (`snaq:fig1`): the network has two cycles, `Snaq.fig1Cycle₁` and
`Snaq.fig1Cycle₂`, and every cycle is one of them. -/
theorem fig1_cycles : (fig1Cycle₁ γ₁ γ₂ ℓ s).top ≠ (fig1Cycle₂ γ₁ γ₂ ℓ s).top ∧
    ∀ γ S₁ S₂ ℓ' B, Net.cycle γ S₁ S₂ ℓ' B ∈ (fig1 γ₁ γ₂ ℓ s).subnets →
      Net.cycle γ S₁ S₂ ℓ' B = (fig1Cycle₁ γ₁ γ₂ ℓ s).top ∨
        Net.cycle γ S₁ S₂ ℓ' B = (fig1Cycle₂ γ₁ γ₂ ℓ s).top := by
  refine ⟨by simp [Net.Cycle.top, fig1Cycle₁, fig1Cycle₂], ?_⟩
  intro γ S₁ S₂ ℓ' B h
  simp only [fig1, fig1W, Net.subnets, Side.subnets, List.cons_append, List.nil_append,
    List.append_nil, List.mem_cons, Net.cycle.injEq, reduceCtorEq, List.not_mem_nil,
    or_false] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **`k₁ = 3` and `k₂ = 4`** (`snaq:fig1`): the cycle of `γ₁` has three nodes, that of `γ₂` four in
the semidirected network (the root, its top node in the rooted network, is suppressed). -/
theorem fig1_size : (fig1Cycle₁ γ₁ γ₂ ℓ s).size = 3 ∧ (fig1Cycle₂ γ₁ γ₂ ℓ s).size = 4 := by
  have h₁ : (fig1Cycle₁ γ₁ γ₂ ℓ s).top ≠ fig1 γ₁ γ₂ ℓ s := by
    simp [Net.Cycle.top, fig1Cycle₁, fig1]
  have h₂ : (fig1Cycle₂ γ₁ γ₂ ℓ s).top = fig1 γ₁ γ₂ ℓ s := rfl
  constructor
  · simp only [Net.Cycle.size, Net.Cycle.components, h₁, ite_false]
    simp [fig1Cycle₁, Side.nodes]
  · simp only [Net.Cycle.size, Net.Cycle.components, h₂, ite_true]
    simp [fig1Cycle₂, Side.nodes]

end Cycles

/-! ### The rooted networks with the root on a pendant edge -/

/-- The 4-cycle of the hybridization `γ₂` with the top node `p` (Fig. 1 rooted elsewhere than on
this cycle). -/
def fig1P (γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) : PNet Fig1Taxon :=
  .cycle γ₂ (.node (ℓ ps₂) (ℓ (pendant E)) (.leaf E) (.hyb (ℓ s₂h₂)))
    (.node (ℓ pq) (ℓ (pendant G)) (.leaf G) (.hyb (ℓ qh₂))) (ℓ (pendant F)) (.leaf F)

/-- The 3-cycle of the hybridization `γ₁` with the top node `s₁` (Fig. 1 rooted on the side of `A`
and `B`): `w` on its other side, with `p` below it. -/
def fig1C₁ (γ₁ γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) : PNet Fig1Taxon :=
  .cycle γ₁ (.hyb (ℓ s₁h₁)) (.node (ℓ ws₁) (ℓ pw) (fig1P γ₂ ℓ) (.hyb (ℓ wh₁))) (ℓ h₁cd)
    (.tree (ℓ (pendant C)) (.leaf C) (ℓ (pendant D)) (.leaf D))

/-- **Fig. 1 rooted on the pendant edge of `A`**, at distance `s` from `A`. -/
def fig1RootA (γ₁ γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) (s : ℝ) : PNet Fig1Taxon :=
  .tree s (.leaf A) (ℓ (pendant A) - s) (.tree (ℓ (pendant B)) (.leaf B) (ℓ s₁ab) (fig1C₁ γ₁ γ₂ ℓ))

/-- **Fig. 1 rooted on the pendant edge of `B`**, at distance `s` from `B`. -/
def fig1RootB (γ₁ γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) (s : ℝ) : PNet Fig1Taxon :=
  .tree s (.leaf B) (ℓ (pendant B) - s) (.tree (ℓ (pendant A)) (.leaf A) (ℓ s₁ab) (fig1C₁ γ₁ γ₂ ℓ))

/-- **Fig. 1 rooted on the pendant edge of `E`**, at distance `s` from `E`: `s₂` is the top node of
the cycle of `γ₂`. -/
def fig1RootE (γ₁ γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) (s : ℝ) : PNet Fig1Taxon :=
  .tree s (.leaf E) (ℓ (pendant E) - s)
    (.cycle γ₂ (.hyb (ℓ s₂h₂))
      (.node (ℓ ps₂) (ℓ pw) (fig1W γ₁ ℓ) (.node (ℓ pq) (ℓ (pendant G)) (.leaf G) (.hyb (ℓ qh₂))))
      (ℓ (pendant F)) (.leaf F))

/-- **Fig. 1 rooted on the pendant edge of `G`**, at distance `s` from `G`: `q` is the top node of
the cycle of `γ₂`. -/
def fig1RootG (γ₁ γ₂ : ℝ) (ℓ : Fig1Edge → ℝ) (s : ℝ) : PNet Fig1Taxon :=
  .tree s (.leaf G) (ℓ (pendant G) - s)
    (.cycle γ₂
      (.node (ℓ pq) (ℓ pw) (fig1W γ₁ ℓ) (.node (ℓ ps₂) (ℓ (pendant E)) (.leaf E) (.hyb (ℓ s₂h₂))))
      (.hyb (ℓ qh₂)) (ℓ (pendant F)) (.leaf F))

/-! ### The vertices of the terms as the nodes of Fig. 1 (center)

The vertices of the graph of a term do not depend on its parameters; the maps are given on the
terms with all parameters `0`. -/

/-- The vertices of `Snaq.fig1W` as nodes of Fig. 1 (center). -/
def fig1WNm : (fig1W 0 fun _ => 0).Vert → Fig1Node
  | .top => w
  | .side₁ .node => s₁
  | .side₁ (.pendant .root) => ab
  | .side₁ (.pendant (.left ())) => leaf A
  | .side₁ (.pendant (.right ())) => leaf B
  | .hyb => h₁
  | .below .root => cd
  | .below (.left ()) => leaf C
  | .below (.right ()) => leaf D

/-- The vertices of `Snaq.fig1` as nodes of Fig. 1 (center) (the root, which is not one, goes to
`p`). -/
def fig1Nm : (fig1 0 0 (fun _ => 0) 0).Vert → Fig1Node
  | .top => p
  | .side₁ .node => p
  | .side₁ (.pendant v) => fig1WNm v
  | .side₁ (.rest .node) => s₂
  | .side₁ (.rest (.pendant ())) => leaf E
  | .side₂ .node => q
  | .side₂ (.pendant ()) => leaf G
  | .hyb => h₂
  | .below () => leaf F

/-- The vertices of `Snaq.fig1C₁` as nodes of Fig. 1 (center). -/
def fig1C₁Nm : (fig1C₁ 0 0 fun _ => 0).Vert → Fig1Node
  | .top => s₁
  | .side₂ .node => w
  | .side₂ (.pendant .top) => p
  | .side₂ (.pendant (.side₁ .node)) => s₂
  | .side₂ (.pendant (.side₁ (.pendant ()))) => leaf E
  | .side₂ (.pendant (.side₂ .node)) => q
  | .side₂ (.pendant (.side₂ (.pendant ()))) => leaf G
  | .side₂ (.pendant .hyb) => h₂
  | .side₂ (.pendant (.below ())) => leaf F
  | .hyb => h₁
  | .below .root => cd
  | .below (.left ()) => leaf C
  | .below (.right ()) => leaf D

/-- The vertices of `Snaq.fig1RootA` as nodes of Fig. 1 (center). -/
def fig1RootANm : (fig1RootA 0 0 (fun _ => 0) 0).Vert → Fig1Node
  | .root => ab
  | .left () => leaf A
  | .right .root => ab
  | .right (.left ()) => leaf B
  | .right (.right v) => fig1C₁Nm v

/-- The vertices of `Snaq.fig1RootB` as nodes of Fig. 1 (center). -/
def fig1RootBNm : (fig1RootB 0 0 (fun _ => 0) 0).Vert → Fig1Node
  | .root => ab
  | .left () => leaf B
  | .right .root => ab
  | .right (.left ()) => leaf A
  | .right (.right v) => fig1C₁Nm v

/-- The vertices of `Snaq.fig1RootE` as nodes of Fig. 1 (center). -/
def fig1RootENm : (fig1RootE 0 0 (fun _ => 0) 0).Vert → Fig1Node
  | .root => s₂
  | .left () => leaf E
  | .right .top => s₂
  | .right (.side₂ .node) => p
  | .right (.side₂ (.pendant v)) => fig1WNm v
  | .right (.side₂ (.rest .node)) => q
  | .right (.side₂ (.rest (.pendant ()))) => leaf G
  | .right .hyb => h₂
  | .right (.below ()) => leaf F

/-- The vertices of `Snaq.fig1RootG` as nodes of Fig. 1 (center). -/
def fig1RootGNm : (fig1RootG 0 0 (fun _ => 0) 0).Vert → Fig1Node
  | .root => q
  | .left () => leaf G
  | .right .top => q
  | .right (.side₁ .node) => p
  | .right (.side₁ (.pendant v)) => fig1WNm v
  | .right (.side₁ (.rest .node)) => s₂
  | .right (.side₁ (.rest (.pendant ()))) => leaf E
  | .right .hyb => h₂
  | .right (.below ()) => leaf F

/-- The checks of `Snaq.nonempty_sdIso_netRooted` for a term `N` (with all parameters `0`) and the
map `nm` of its vertices to the nodes of Fig. 1 (center): `nm` is a bijection from the vertices
other than the root, the children of the root are tree nodes not joined by an edge, and `nm` keeps
the edges, the hybrid edges and the labels. -/
def Fig1Checks (N : PNet Fig1Taxon) (nm : N.Vert → Fig1Node) : Prop :=
  Function.Bijective (fun v : {v : N.Vert // v ≠ N.root} => nm v.1) ∧
    (∀ v, N.toGraph.Adj N.root v → ¬ TwoParents N v) ∧
    (∀ a b, N.toGraph.Adj N.root a → N.toGraph.Adj N.root b → ¬ N.toGraph.Adj a b) ∧
    (∀ a b : {v : N.Vert // v ≠ N.root},
      Linked fig1Center (nm a.1) (nm b.1) ↔ NetLinked N a.1 b.1) ∧
    (∀ a b : {v : N.Vert // v ≠ N.root}, Arrow fig1Center (nm a.1) (nm b.1) ↔ NetArrow N a.1 b.1) ∧
    ∀ (v : {v : N.Vert // v ≠ N.root}) (x : Fig1Taxon), N.toGraph.label v.1 = some x →
      fig1Center.leaf x = nm v.1

instance (N : PNet Fig1Taxon) (nm : N.Vert → Fig1Node) : Decidable (Fig1Checks N nm) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

theorem fig1_checks : Fig1Checks (fig1 0 0 (fun _ => 0) 0) fig1Nm := by decide +kernel

theorem fig1RootA_checks : Fig1Checks (fig1RootA 0 0 (fun _ => 0) 0) fig1RootANm := by
  decide +kernel

theorem fig1RootB_checks : Fig1Checks (fig1RootB 0 0 (fun _ => 0) 0) fig1RootBNm := by
  decide +kernel

theorem fig1RootE_checks : Fig1Checks (fig1RootE 0 0 (fun _ => 0) 0) fig1RootENm := by
  decide +kernel

theorem fig1RootG_checks : Fig1Checks (fig1RootG 0 0 (fun _ => 0) 0) fig1RootGNm := by
  decide +kernel

/-- **The criterion with the checks.** -/
theorem nonempty_sdIso_center_of_checks {N : PNet Fig1Taxon} {nm : N.Vert → Fig1Node}
    (hc : Fig1Checks N nm) (hN : N.WellFormed) (h2 : 2 ≤ N.leaves.length)
    (hX : ∀ x, x ∈ N.leaves)
    (hl : lsa (netRooted_isPhylogenetic hN h2 hX) Set.univ Set.univ_nonempty =
      (netRooted N hN h2 hX).root) :
    Nonempty (Banos2019.SDIso (semidirected (netRooted_isPhylogenetic hN h2 hX)
      (netRooted_isBinary hN h2 hX) inferInstance) fig1Center) := by
  obtain ⟨hbij, hT, hrc, hL, hA, hleaf⟩ := hc
  exact nonempty_sdIso_netRooted hN h2 hX hl fig1Center fig1Center_noParallel
    (Equiv.ofBijective _ hbij) hT hrc hL hA hleaf

/-! ### The semidirected network of Fig. 1 and the outgroups -/

section Outgroups

variable {γ₁ γ₂ : ℝ} {ℓ : Fig1Edge → ℝ} {s : ℝ}

/-- The root of `Snaq.fig1` is the lowest stable ancestor of the taxa: the paths from the root to
`G` (through `q`) and to `E` (through `p` and `s₂`) meet only at the root. -/
theorem fig1_lsa (hp : Fig1Pos γ₁ γ₂ ℓ s) :
    lsa (netRooted_isPhylogenetic (fig1_wellFormed hp) fig1_two_le fig1_mem_leaves) Set.univ
      Set.univ_nonempty = (fig1Rooted hp).root := by
  apply lsa_eq_root_of_forall
  intro v hv
  have hroot := netRooted_root (fig1_wellFormed hp) (fig1_two_le (γ₁ := γ₁) (γ₂ := γ₂) (ℓ := ℓ)
    (s := s)) fig1_mem_leaves
  rw [hroot] at hv ⊢
  have adj : ∀ a b : (fig1 γ₁ γ₂ ℓ s).Vert, (fig1 γ₁ γ₂ ℓ s).toGraph.Adj a b →
      (fig1Rooted hp).graph.Adj a b := fun a b h => (netRooted_adj _ _ _).2 h
  by_cases hq : v = .side₂ .node ∨ v = .side₂ (.pendant ())
  · -- the path to `E`
    refine ⟨E, ?_⟩
    rw [netRooted_leaf (fig1_wellFormed hp) fig1_two_le fig1_mem_leaves
      (v := .side₁ (.rest (.pendant ()))) rfl]
    have h₁ : (.side₁ .node : (fig1 γ₁ γ₂ ℓ s).Vert) ≠ v := by
      rcases hq with rfl | rfl <;> exact fun h => by cases h
    have h₂ : (.side₁ (.rest .node) : (fig1 γ₁ γ₂ ℓ s).Vert) ≠ v := by
      rcases hq with rfl | rfl <;> exact fun h => by cases h
    have h₃ : (.side₁ (.rest (.pendant ())) : (fig1 γ₁ γ₂ ℓ s).Vert) ≠ v := by
      rcases hq with rfl | rfl <;> exact fun h => by cases h
    exact hasPathAvoiding_step (Ne.symm hv) h₁ (adj _ _ rfl)
      (hasPathAvoiding_step h₁ h₂ (adj _ _ rfl)
        (hasPathAvoiding_step h₂ h₃ (adj _ _ rfl) (hasPathAvoiding_refl h₃)))
  · -- the path to `G`
    refine ⟨G, ?_⟩
    rw [netRooted_leaf (fig1_wellFormed hp) fig1_two_le fig1_mem_leaves
      (v := .side₂ (.pendant ())) rfl]
    have h₁ : (.side₂ .node : (fig1 γ₁ γ₂ ℓ s).Vert) ≠ v := fun h => hq (Or.inl h.symm)
    have h₂ : (.side₂ (.pendant ()) : (fig1 γ₁ γ₂ ℓ s).Vert) ≠ v := fun h => hq (Or.inr h.symm)
    exact hasPathAvoiding_step (Ne.symm hv) h₁ (adj _ _ rfl)
      (hasPathAvoiding_step h₁ h₂ (adj _ _ rfl) (hasPathAvoiding_refl h₂))

/-- **The semidirected network of the rooted network of Fig. 1 (left) is the network of Fig. 1
(center)** (`snaq:fig1`). -/
theorem fig1_sdIso_center (hp : Fig1Pos γ₁ γ₂ ℓ s) :
    Nonempty (Banos2019.SDIso (fig1SD hp) fig1Center) :=
  nonempty_sdIso_center_of_checks (N := fig1 γ₁ γ₂ ℓ s) (nm := fig1Nm) fig1_checks _ _ _
    (fig1_lsa hp)

/-! ### The taxa that can be outgroups -/

theorem fig1RootA_leaves : (fig1RootA γ₁ γ₂ ℓ s).leaves = [A, B, E, G, F, C, D] := rfl

theorem fig1RootA_wellFormed (hp : Fig1Params γ₁ γ₂ ℓ) (hs : 0 < s ∧ s < ℓ (pendant A)) :
    (fig1RootA γ₁ γ₂ ℓ s).WellFormed := by
  obtain ⟨h₁, h₁', h₂, h₂', hℓ⟩ := hp
  refine ⟨?_, by rw [fig1RootA_leaves]; decide⟩
  simp only [fig1RootA, fig1C₁, fig1P, Net.IsMetric, Side.IsMetric, Side.nodes, hℓ, sub_pos,
    hs.1, hs.2, h₁, h₁', h₂, h₂', and_self, ne_eq, reduceCtorEq, not_false_eq_true, or_true]

theorem fig1RootA_two_le : 2 ≤ (fig1RootA γ₁ γ₂ ℓ s).leaves.length := by
  rw [fig1RootA_leaves]; decide

theorem fig1RootA_mem_leaves (x : Fig1Taxon) : x ∈ (fig1RootA γ₁ γ₂ ℓ s).leaves := by
  rw [fig1RootA_leaves]
  cases x <;> decide

/-- **`A` can be an outgroup** (`snaq:fig1`): the rooted network `Snaq.fig1RootA`, whose root is the
parent of the leaf `A`, has the semidirected network of Fig. 1. -/
theorem fig1_outgroup_A (hp : Fig1Pos γ₁ γ₂ ℓ s) (s' : ℝ) (hs' : 0 < s' ∧ s' < ℓ (pendant A)) :
    let R := netRooted (fig1RootA γ₁ γ₂ ℓ s') (fig1RootA_wellFormed hp.1 hs') fig1RootA_two_le
      fig1RootA_mem_leaves
    ∃ (hR : R.IsPhylogenetic) (hB : R.IsBinary), R.graph.Adj R.root (R.leaf A) ∧
      Nonempty (Banos2019.SDIso (semidirected hR hB inferInstance) (fig1SD hp)) := by
  intro R
  have hN := fig1RootA_wellFormed hp.1 hs'
  have hl := lsa_netRooted_of_adj_leaf hN fig1RootA_two_le fig1RootA_mem_leaves
    (v := .left ()) (x := A) rfl rfl
  refine ⟨netRooted_isPhylogenetic _ _ _, netRooted_isBinary _ _ _, ?_, ?_⟩
  · rw [netRooted_root, netRooted_leaf hN fig1RootA_two_le fig1RootA_mem_leaves (v := .left ()) rfl]
    exact (netRooted_adj hN fig1RootA_two_le fig1RootA_mem_leaves).2 rfl
  · obtain ⟨ι⟩ := nonempty_sdIso_center_of_checks (N := fig1RootA γ₁ γ₂ ℓ s') (nm := fig1RootANm)
      fig1RootA_checks hN fig1RootA_two_le fig1RootA_mem_leaves hl
    obtain ⟨κ⟩ := fig1_sdIso_center hp
    exact ⟨ι.trans κ.symm⟩

theorem fig1RootB_leaves : (fig1RootB γ₁ γ₂ ℓ s).leaves = [B, A, E, G, F, C, D] := rfl

theorem fig1RootB_wellFormed (hp : Fig1Params γ₁ γ₂ ℓ) (hs : 0 < s ∧ s < ℓ (pendant B)) :
    (fig1RootB γ₁ γ₂ ℓ s).WellFormed := by
  obtain ⟨h₁, h₁', h₂, h₂', hℓ⟩ := hp
  refine ⟨?_, by rw [fig1RootB_leaves]; decide⟩
  simp only [fig1RootB, fig1C₁, fig1P, Net.IsMetric, Side.IsMetric, Side.nodes, hℓ, sub_pos,
    hs.1, hs.2, h₁, h₁', h₂, h₂', and_self, ne_eq, reduceCtorEq, not_false_eq_true, or_true]

theorem fig1RootB_two_le : 2 ≤ (fig1RootB γ₁ γ₂ ℓ s).leaves.length := by
  rw [fig1RootB_leaves]; decide

theorem fig1RootB_mem_leaves (x : Fig1Taxon) : x ∈ (fig1RootB γ₁ γ₂ ℓ s).leaves := by
  rw [fig1RootB_leaves]
  cases x <;> decide

/-- **`B` can be an outgroup** (`snaq:fig1`): the rooted network `Snaq.fig1RootB`, whose root is the
parent of the leaf `B`, has the semidirected network of Fig. 1. -/
theorem fig1_outgroup_B (hp : Fig1Pos γ₁ γ₂ ℓ s) (s' : ℝ) (hs' : 0 < s' ∧ s' < ℓ (pendant B)) :
    let R := netRooted (fig1RootB γ₁ γ₂ ℓ s') (fig1RootB_wellFormed hp.1 hs') fig1RootB_two_le
      fig1RootB_mem_leaves
    ∃ (hR : R.IsPhylogenetic) (hB : R.IsBinary), R.graph.Adj R.root (R.leaf B) ∧
      Nonempty (Banos2019.SDIso (semidirected hR hB inferInstance) (fig1SD hp)) := by
  intro R
  have hN := fig1RootB_wellFormed hp.1 hs'
  have hl := lsa_netRooted_of_adj_leaf hN fig1RootB_two_le fig1RootB_mem_leaves
    (v := .left ()) (x := B) rfl rfl
  refine ⟨netRooted_isPhylogenetic _ _ _, netRooted_isBinary _ _ _, ?_, ?_⟩
  · rw [netRooted_root, netRooted_leaf hN fig1RootB_two_le fig1RootB_mem_leaves (v := .left ()) rfl]
    exact (netRooted_adj hN fig1RootB_two_le fig1RootB_mem_leaves).2 rfl
  · obtain ⟨ι⟩ := nonempty_sdIso_center_of_checks (N := fig1RootB γ₁ γ₂ ℓ s') (nm := fig1RootBNm)
      fig1RootB_checks hN fig1RootB_two_le fig1RootB_mem_leaves hl
    obtain ⟨κ⟩ := fig1_sdIso_center hp
    exact ⟨ι.trans κ.symm⟩

theorem fig1RootE_leaves : (fig1RootE γ₁ γ₂ ℓ s).leaves = [E, A, B, C, D, G, F] := rfl

theorem fig1RootE_wellFormed (hp : Fig1Params γ₁ γ₂ ℓ) (hs : 0 < s ∧ s < ℓ (pendant E)) :
    (fig1RootE γ₁ γ₂ ℓ s).WellFormed := by
  obtain ⟨h₁, h₁', h₂, h₂', hℓ⟩ := hp
  refine ⟨?_, by rw [fig1RootE_leaves]; decide⟩
  simp only [fig1RootE, fig1W, Net.IsMetric, Side.IsMetric, Side.nodes, hℓ, sub_pos,
    hs.1, hs.2, h₁, h₁', h₂, h₂', and_self, ne_eq, reduceCtorEq, not_false_eq_true, true_or,
    or_true]

theorem fig1RootE_two_le : 2 ≤ (fig1RootE γ₁ γ₂ ℓ s).leaves.length := by
  rw [fig1RootE_leaves]; decide

theorem fig1RootE_mem_leaves (x : Fig1Taxon) : x ∈ (fig1RootE γ₁ γ₂ ℓ s).leaves := by
  rw [fig1RootE_leaves]
  cases x <;> decide

/-- **`E` can be an outgroup** (`snaq:fig1`): the rooted network `Snaq.fig1RootE`, whose root is the
parent of the leaf `E`, has the semidirected network of Fig. 1. -/
theorem fig1_outgroup_E (hp : Fig1Pos γ₁ γ₂ ℓ s) (s' : ℝ) (hs' : 0 < s' ∧ s' < ℓ (pendant E)) :
    let R := netRooted (fig1RootE γ₁ γ₂ ℓ s') (fig1RootE_wellFormed hp.1 hs') fig1RootE_two_le
      fig1RootE_mem_leaves
    ∃ (hR : R.IsPhylogenetic) (hB : R.IsBinary), R.graph.Adj R.root (R.leaf E) ∧
      Nonempty (Banos2019.SDIso (semidirected hR hB inferInstance) (fig1SD hp)) := by
  intro R
  have hN := fig1RootE_wellFormed hp.1 hs'
  have hl := lsa_netRooted_of_adj_leaf hN fig1RootE_two_le fig1RootE_mem_leaves
    (v := .left ()) (x := E) rfl rfl
  refine ⟨netRooted_isPhylogenetic _ _ _, netRooted_isBinary _ _ _, ?_, ?_⟩
  · rw [netRooted_root, netRooted_leaf hN fig1RootE_two_le fig1RootE_mem_leaves (v := .left ()) rfl]
    exact (netRooted_adj hN fig1RootE_two_le fig1RootE_mem_leaves).2 rfl
  · obtain ⟨ι⟩ := nonempty_sdIso_center_of_checks (N := fig1RootE γ₁ γ₂ ℓ s') (nm := fig1RootENm)
      fig1RootE_checks hN fig1RootE_two_le fig1RootE_mem_leaves hl
    obtain ⟨κ⟩ := fig1_sdIso_center hp
    exact ⟨ι.trans κ.symm⟩

theorem fig1RootG_leaves : (fig1RootG γ₁ γ₂ ℓ s).leaves = [G, A, B, C, D, E, F] := rfl

theorem fig1RootG_wellFormed (hp : Fig1Params γ₁ γ₂ ℓ) (hs : 0 < s ∧ s < ℓ (pendant G)) :
    (fig1RootG γ₁ γ₂ ℓ s).WellFormed := by
  obtain ⟨h₁, h₁', h₂, h₂', hℓ⟩ := hp
  refine ⟨?_, by rw [fig1RootG_leaves]; decide⟩
  simp only [fig1RootG, fig1W, Net.IsMetric, Side.IsMetric, Side.nodes, hℓ, sub_pos,
    hs.1, hs.2, h₁, h₁', h₂, h₂', and_self, ne_eq, reduceCtorEq, not_false_eq_true, true_or]

theorem fig1RootG_two_le : 2 ≤ (fig1RootG γ₁ γ₂ ℓ s).leaves.length := by
  rw [fig1RootG_leaves]; decide

theorem fig1RootG_mem_leaves (x : Fig1Taxon) : x ∈ (fig1RootG γ₁ γ₂ ℓ s).leaves := by
  rw [fig1RootG_leaves]
  cases x <;> decide

/-- **`G` can be an outgroup** (`snaq:fig1`): the rooted network `Snaq.fig1RootG`, whose root is the
parent of the leaf `G`, has the semidirected network of Fig. 1. -/
theorem fig1_outgroup_G (hp : Fig1Pos γ₁ γ₂ ℓ s) (s' : ℝ) (hs' : 0 < s' ∧ s' < ℓ (pendant G)) :
    let R := netRooted (fig1RootG γ₁ γ₂ ℓ s') (fig1RootG_wellFormed hp.1 hs') fig1RootG_two_le
      fig1RootG_mem_leaves
    ∃ (hR : R.IsPhylogenetic) (hB : R.IsBinary), R.graph.Adj R.root (R.leaf G) ∧
      Nonempty (Banos2019.SDIso (semidirected hR hB inferInstance) (fig1SD hp)) := by
  intro R
  have hN := fig1RootG_wellFormed hp.1 hs'
  have hl := lsa_netRooted_of_adj_leaf hN fig1RootG_two_le fig1RootG_mem_leaves
    (v := .left ()) (x := G) rfl rfl
  refine ⟨netRooted_isPhylogenetic _ _ _, netRooted_isBinary _ _ _, ?_, ?_⟩
  · rw [netRooted_root, netRooted_leaf hN fig1RootG_two_le fig1RootG_mem_leaves (v := .left ()) rfl]
    exact (netRooted_adj hN fig1RootG_two_le fig1RootG_mem_leaves).2 rfl
  · obtain ⟨ι⟩ := nonempty_sdIso_center_of_checks (N := fig1RootG γ₁ γ₂ ℓ s') (nm := fig1RootGNm)
      fig1RootG_checks hN fig1RootG_two_le fig1RootG_mem_leaves hl
    obtain ⟨κ⟩ := fig1_sdIso_center hp
    exact ⟨ι.trans κ.symm⟩

/-! ### The taxa that cannot be outgroups -/

/-- **`C` cannot be an outgroup** (`snaq:fig1`): no binary rooted network whose root is the parent
of the leaf `C` has the semidirected network of Fig. 1. In Fig. 1 (center) the one edge at `C`
joins it to `cd`, whose tree edge to the hybrid node `h₁` would have to point to `h₁`, giving it a
third parent. -/
theorem fig1_not_outgroup_C (hp : Fig1Pos γ₁ γ₂ ℓ s) {V E : Type*} (M : RootedNetwork V E Fig1Taxon)
    (hM : M.IsPhylogenetic) (hB : M.IsBinary) (hx : M.graph.Adj M.root (M.leaf C)) :
    IsEmpty (Banos2019.SDIso (semidirected hM hB inferInstance) (fig1SD hp)) := by
  obtain ⟨κ⟩ := fig1_sdIso_center hp
  have h := isEmpty_sdIso_of_hybrid_grandparent hM hB hx fig1Center (a := cd) (h := h₁)
    (u₁ := s₁) (u₂ := w) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨fun ι => h.false (ι.trans κ)⟩

/-- **`D` cannot be an outgroup** (`snaq:fig1`), for the same reason as `C`. -/
theorem fig1_not_outgroup_D (hp : Fig1Pos γ₁ γ₂ ℓ s) {V E : Type*} (M : RootedNetwork V E Fig1Taxon)
    (hM : M.IsPhylogenetic) (hB : M.IsBinary) (hx : M.graph.Adj M.root (M.leaf D)) :
    IsEmpty (Banos2019.SDIso (semidirected hM hB inferInstance) (fig1SD hp)) := by
  obtain ⟨κ⟩ := fig1_sdIso_center hp
  have h := isEmpty_sdIso_of_hybrid_grandparent hM hB hx fig1Center (a := cd) (h := h₁)
    (u₁ := s₁) (u₂ := w) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  exact ⟨fun ι => h.false (ι.trans κ)⟩

/-- **`F` cannot be an outgroup** (`snaq:fig1`): in Fig. 1 (center) the one edge at `F` is a tree
edge to the hybrid node `h₂`, which a root on the pendant edge of `F` would make a third parent of
`h₂`. -/
theorem fig1_not_outgroup_F (hp : Fig1Pos γ₁ γ₂ ℓ s) {V E : Type*} (M : RootedNetwork V E Fig1Taxon)
    (hM : M.IsPhylogenetic) (hB : M.IsBinary) (hx : M.graph.Adj M.root (M.leaf F)) :
    IsEmpty (Banos2019.SDIso (semidirected hM hB inferInstance) (fig1SD hp)) := by
  obtain ⟨κ⟩ := fig1_sdIso_center hp
  have h := isEmpty_sdIso_of_hybrid_parent hM hB hx fig1Center (h := h₂) (u₁ := s₂) (u₂ := q)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨fun ι => h.false (ι.trans κ)⟩

/-- **The outgroups of Fig. 1** (`snaq:fig1`): a taxon can be an outgroup of the semidirected
network of Fig. 1 exactly when it is `A`, `B`, `E` or `G`. The caption of Fig. 1 says that `C`, `G`
and `E` cannot be outgroups; in the network as drawn, `G` and `E` can, and `C`, `D` and `F`
cannot. -/
theorem fig1_canBeOutgroup_iff (hp : Fig1Pos γ₁ γ₂ ℓ s) (x : Fig1Taxon) :
    CanBeOutgroup (fig1SD hp) x ↔ x = A ∨ x = B ∨ x = E ∨ x = G := by
  constructor
  · rintro ⟨V, E, M, hM, hB, hx, ⟨ι⟩⟩
    cases x
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact ((fig1_not_outgroup_C hp M hM hB hx).false ι).elim
    · exact ((fig1_not_outgroup_D hp M hM hB hx).false ι).elim
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact ((fig1_not_outgroup_F hp M hM hB hx).false ι).elim
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have half : ∀ x, 0 < ℓ (pendant x) / 2 ∧ ℓ (pendant x) / 2 < ℓ (pendant x) := fun x =>
      ⟨half_pos (hp.1.2.2.2.2 _), half_lt_self (hp.1.2.2.2.2 _)⟩
    rintro (rfl | rfl | rfl | rfl)
    · obtain ⟨hR, hB, hx, hι⟩ := fig1_outgroup_A hp _ (half A)
      exact ⟨_, _, _, hR, hB, hx, hι⟩
    · obtain ⟨hR, hB, hx, hι⟩ := fig1_outgroup_B hp _ (half B)
      exact ⟨_, _, _, hR, hB, hx, hι⟩
    · obtain ⟨hR, hB, hx, hι⟩ := fig1_outgroup_E hp _ (half E)
      exact ⟨_, _, _, hR, hB, hx, hι⟩
    · obtain ⟨hR, hB, hx, hι⟩ := fig1_outgroup_G hp _ (half G)
      exact ⟨_, _, _, hR, hB, hx, hι⟩

end Outgroups

end Snaq
