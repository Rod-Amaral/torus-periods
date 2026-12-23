import TorusFiveWingClassify
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

theorem code_small (s:Vec):ruleId s rulebook<100:=by
  have P:∀e∈rulebook,e.2<100:=by decide +kernel
  suffices G:∀l:Book,(∀e∈l,e.2<100) → ruleId s l<100 from G _ P
  intro l
  induction l with
  | nil=>simp [ruleId]
  | cons e l ih=>
    intro E
    rw [ruleId]
    split
    · exact E e List.mem_cons_self
    exact ih fun f W=>E f (List.mem_cons_of_mem _ W)

theorem card_mass (M:Map') (x y:ℕ) (u:K):
    cardId M x y u / 100=span (loadMap M) u:=by
  have:=code_small (arrangementOf (score M x y u))
  unfold cardId;omega

theorem card_rule (M:Map') (x y:ℕ) (u:K):
    cardId M x y u % 100=ruleId (arrangementOf (score M x y u)) rulebook:=by
  have:=code_small (arrangementOf (score M x y u))
  unfold cardId;omega

def Snapshot (z:ℕ→ℤ) (p:ℤ) (u:K):Map':=fun h=>
   let N:=populations (design z p)
   cardId (lines z h (augment p 2 u) 1) (beam N h u 1) (beam N h u 2)

def masses (M:Map'):Map':=fun i u=>M i u/100

theorem mass_at (z:ℕ→ℤ) (h:K) (p:ℤ) (u v:K):
   masses (Snapshot z p u) h v=strip z h (augment p 2 u) 3 v:=by
  unfold masses Snapshot
  rw [card_mass,load_lines,total_strip]

theorem sight (z:ℕ→ℤ) (h:K) (p:ℤ) (u v r:K):
    farther z h (augment (augment p 2 u) 3 v) 3 r=beam (masses (Snapshot z p u)) h v r:=by
  let q:=augment p 2 u
  have P (g s:K):bulk z g (augment (augment q 3 v) 3 s) 4=strip z g q 3 (v+s):=
    sum_congr rfl fun i _=>hits_eq _ _ _ _ (aug_plus q 3 v s)
  unfold farther strip beam
  rw [P,P,mass_at,mass_at,←sub_eq_add_neg]

def consistent (M:Map'):Prop:=
  ∀h u:K,0<masses M h u →
   beam (masses M) h u 1≤27 ∧ beam (masses M) h u 2≤27 ∧
   safety (M h u%100) (beam (masses M) h u 1) (beam (masses M) h u 2) (beam (masses M) h u 0)
instance (M:Map'):Decidable (consistent M):=by unfold consistent;infer_instance

theorem actual (H:Feasible 3 4 9 z) (E:SameBase (trim z) p) (u:K):
    consistent (Snapshot (trim z) p u):=by
  have cap:FitsSlots 3 4 4 (trim z):=Feasible.slots (b:=4) (by decide:0<4) H
  intro h v U
  rw [←sight,←sight,←sight]
  let q:=augment p 2 u
  let s:=augment q 3 v
  have D (r:K) (N:r≠0):farther (trim z) h s 3 r≤27:=by
    obtain ⟨i,J⟩:∃i:K,0<hits (trim z) h i s 4:=by
      by_contra! L
      rw [mass_at] at U
      exact U.ne' (sum_eq_zero (s:=univ) (fun i _=>Nat.eq_zero_of_le_zero (L i)))
    obtain ⟨w,W⟩:∃w:K,0<tag (trim z) h i s 4 w:=by
      by_contra! L
      have P:=census (trim z) h i s 2
      rw [sum_eq_zero (fun k _=>Nat.eq_zero_of_le_zero (L k))] at P
      exact J.ne P
    have V:ActiveAt (trim z) h i (augment s 4 w) 3:=(active _ _ _ _ 3).mpr W
    have B:=cover_cost cap (by decide) V r (.inl N)
    rw [at_digit (trim z) h i s 3 w r] at B
    omega
  refine ⟨D 1 (by decide),D 2 (by decide),?_⟩
  have P:=plays cap h q v (by decide:1<4)
  have A:=more_distant H E h u 1
  have B:=more_distant H E h u 2
  unfold q at P
  rw [second_field A B] at P
  unfold Snapshot
  rw [card_rule]
  exact signed.safe (avoid (p:=s) cap P)

#print axioms actual

end Torus.Pencil.Fuse.Wing
