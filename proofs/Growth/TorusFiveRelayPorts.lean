import TorusFiveRelayReserve
import TorusFiveMeldLimit
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}
variable [Fact q.Prime]

open scoped Classical
noncomputable section

def Board.ports (F:Board q a b t) (x:ZMod 2) :=
  (F.solids x univ).image (fun i=>F.e (i,x))

def Board.tokens (F:Board q a b t) (x y:ZMod 2) (i:Fin t) :=
  if F.Solid (i,x) ∧ F.e (i,x) ∈ F.ports y then F.pal (i,x) else {F.S (i,x,0)}

def Board.extra (F:Board q a b t) (x y:ZMod 2) (i:Fin t) :=
  (F.tokens x y i).card-1

theorem Board.port_size (F:Board q a b t) (odd:2<q) (x:ZMod 2) :
    (F.ports x).card=(F.solids x univ).card :=
  card_image_of_injective _ (F.col_inj odd x 0)

omit [Fact q.Prime] in
theorem Board.port_mem {z:ZMod (q^b)} [NeZero q] :
    z ∈ F.ports x ↔ ∃ i,F.Solid (i,x) ∧ F.e (i,x)=z := by
  simp [Board.ports,Board.solids]

theorem Board.token_mem {s:ZMod (2^a)} (h:s∈F.tokens x y i) :
    ∃ u,F.S (i,x,u)=s ∧ (u=0 ∨ F.Solid (i,x) ∧ F.e (i,x) ∈ F.ports y) := by
  unfold Board.tokens at h
  split at h
  · rename_i g
    obtain ⟨u,_,e⟩:=mem_image.mp h
    exact ⟨u,e,.inr g⟩
  exact ⟨0,(mem_singleton.mp h).symm,.inl rfl⟩

theorem Board.spread (F:Board q a b t) (odd:2<q) (xy:x≠y) :
    t+∑ i,F.extra x y i ≤ 2^a := by
  have P:(↑(univ:Finset (Fin t)):Set (Fin t)).PairwiseDisjoint (F.tokens x y) := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro s g h
    obtain ⟨u,f,p⟩:=Board.token_mem g
    obtain ⟨v,e,r⟩:=Board.token_mem h
    have eq:=f.trans e.symm
    rcases p with rfl|⟨a,b⟩
    · rcases r with rfl|⟨a,b⟩
      · exact ne (F.bin_inj xy 0 eq)
      obtain ⟨k,c,d⟩:=Board.port_mem.mp b
      exact ne (F.reserve odd xy a c d.symm eq.symm).symm
    obtain ⟨k,c,d⟩:=Board.port_mem.mp b
    exact ne (F.reserve odd xy a c d.symm eq)
  have size (i:Fin t) : (F.tokens x y i).card=1+F.extra x y i := by
    have pos:0<(F.tokens x y i).card:=by
      unfold Board.tokens
      split
      · exact card_pos.mpr ⟨_,mem_image.mpr ⟨0,mem_univ _,rfl⟩⟩
      simp
    unfold Board.extra;omega
  have A:=card_le_univ (univ.biUnion (F.tokens x y))
  rw [card_biUnion P,ZMod.card] at A
  simp_rw [size] at A
  simpa [sum_add_distrib] using A

#print axioms Board.spread
end

end Torus.Duplex.Ridge
