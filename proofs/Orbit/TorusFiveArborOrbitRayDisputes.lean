import TorusFiveArborOrbitRayShade

namespace Torus.OrbitRay
open Finset TangentProof Near Tall Average
open scoped Classical
noncomputable section

variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {m n r s:ℕ} {I:Type} [Fintype I] {f:I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p
variable {S A B:Finset (XY p)} {x y:XY p} {s:Option (ZMod p)}

def disputed (p q:ℕ) [NeZero q] (f:I→Point) :=
  (univ.erase (0:ZMod q)).biUnion fun x=>apartSet (scene p f (0:ZMod q)) (scene p f x)

omit [Fact p.Prime] in
theorem undisputed (f:I→Point) (z:XY p) (e:z∉disputed p q f) (x:Q):
    z∈scene p f x ↔ z∈scene p f (0:Q):=by
  by_cases a:x=0
  · rw [a]
  have no:z∉apartSet (scene p f (0:Q)) (scene p f x):=
    fun h=>e (mem_biUnion.mpr ⟨x,mem_erase.mpr ⟨a,mem_univ _⟩,h⟩)
  simp only [apartSet,mem_union,mem_sdiff] at no
  tauto

def toll (q:ℕ):=2*(q-1)*q*q

theorem dispute_count (h:Grid q p k d f) (ho:2<q) (lt:∀r,¬heavy q p d univ f 1 r):
    (disputed p q f).card≤toll q*(d+2):=by
  unfold disputed
  apply card_biUnion_le.trans
  have B (x:Q) (hx:x∈univ.erase 0):
      (apartSet (scene p f (0:Q)) (scene p f x)).card≤q*(2*q*(d+2)):=by
    rw [apartSet,card_union_of_disjoint]
    · exact (panel_top h).strip_loss ho 0 x (mem_erase.mp hx).1.symm lt
    exact disjoint_left.mpr fun _ h h'=>(mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have E:=sum_le_sum B
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at E
  exact E.trans (le_of_eq (by unfold toll;ring))

omit [Fact p.Prime] in
theorem no_heavy {u:ℕ} (h:∀r,¬heavy q p d univ f 1 r) (le:u≤d):
    ∀r,¬heavy q p u univ f 1 r:=by
  intro r H
  apply h r
  intro x
  exact (H x).trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 2 le) _)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right le _)))

def stripeLoss (p q:ℕ) (f:I→Point) (z:ZMod r):=q*(p+1)-(stripe f z).card

def disputes (p q r:ℕ) [NeZero q] [NeZero r] (f:I→Point) := univ.biUnion fun z:ZMod r=>
  disputed p q (fun i:stripe f z=>f i)

end
end Torus.OrbitRay
