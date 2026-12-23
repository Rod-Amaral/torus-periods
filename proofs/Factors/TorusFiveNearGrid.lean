import TorusFiveNearRay
namespace Torus.Near
open Finset Tall Average TangentProof
open scoped Classical
variable {p q k d : ℕ} [Fact p.Prime] [Fact q.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "Q" => ZMod q
local notation "P" => ZMod p

def projection (p:ℕ) (f:I→Point) (i:I) := xy p (f i)
def base (q:ℕ) (f:I→Point) (i:I) : ZMod q := (f i).1
def stripe (f:I→Point) (c:Q) := part univ (base q f) c
def scene (p:ℕ) (f:I→Point) (c:Q) := (stripe f c).image (projection p f)

structure Grid (q p k d:ℕ) {I:Type} [Fintype I] (f:I→Point) : Prop where
  lt : q<p
  cap : Cap (q*p) (q^k*p) f
  size : q*(p+1)≤Fintype.card I+d
  enough : d+3≤p+1

variable (h:Grid q p k d f)
include h

theorem Grid.co : Nat.Coprime (q*q^k) (p*p) := by
  have b := (Nat.coprime_primes (Tree.prime q) (Tree.prime p)).mpr h.lt.ne
  exact (b.mul_left (b.pow_left _)).mul_right (b.mul_left (b.pow_left _))

theorem Grid.section (V:Finset I) (line:∀ i∈V, ∀ j∈V, ∀ l∈V, Line q (q^k) (f i) (f j) (f l)) :
    V.card≤p+1 ∧ (3≤V.card → Arc (V.image (projection p f)) ∧
        (V.image (projection p f)).card=V.card) :=
  plane_slice h.co (Tree.prime p) (plane_upper _ (Tree.prime p) ((Tree.prime q).two_le.trans_lt h.lt))
    f h.cap V line

theorem Grid.column (c:Q) : (stripe f c).card≤p+1 ∧ (3≤(stripe f c).card →
    Arc (scene p f c) ∧ (scene p f c).card=(stripe f c).card) := by
  apply h.section
  intro i hi j hj l hl
  have eq (z) (hz:z∈stripe f c) : (f z).1 ≡ (f i).1 [ZMOD q] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ((mem_part.mp hz).2.trans (mem_part.mp hi).2.symm)
  exact ⟨(f j).2-(f i).2,(f l).2-(f i).2,0,1,by simpa using (eq _ hj).sub_right (f i).1,
    by simp,by simpa using (eq _ hl).sub_right (f i).1,by simp⟩

omit h [Fact p.Prime] [Fintype I] in
theorem lost (V:Finset I) (w:I→Q) (many:q*(p+1)≤V.card+d)
    (small:∀ x,(part V w x).card≤p+1) (x:Q) :
    p+1≤(part V w x).card+d := by
  have b := sum_le_card_nsmul (univ.erase x) (fun u => (part V w u).card) (p+1) (fun u _ => small u)
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at b
  have u := add_sum_erase univ (fun e => (part V w e).card) (mem_univ x)
  rw [total] at u
  have eq : q*(p+1)=(q-1)*(p+1)+(p+1) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (Tree.prime q).pos]
  omega

theorem Grid.rows (c:Q) : Arc (scene p f c) ∧ (scene p f c).card=(stripe f c).card ∧
    p+1≤(stripe f c).card+d := by
  have a := lost (p:=p) (d:=d) univ (base q f) (by rw [card_univ];exact h.size)
    (fun x => (h.column x).1) c
  change p+1≤(stripe f c).card+d at a
  obtain ⟨b,t⟩ := (h.column c).2 (by have := h.enough;omega)
  exact ⟨b,t,a⟩

#print axioms Grid.rows
end Torus.Near
