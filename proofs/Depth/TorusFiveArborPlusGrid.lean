import TorusFiveArborGapJump
import TorusFiveArborLockPeriod
namespace Torus.Near
open ArcGap Finset Tall Average TangentProof
open scoped Classical
variable {p q k d m n r s : ℕ} [Fact p.Prime] {I : Type} [Fintype I] {f : I→Point}
local notation "M" => ZMod m
local notation "P" => ZMod p
variable {S:Finset (XY p)}

structure Multi (m n p d:ℕ) {I:Type} [Fintype I] (f:I→Point) : Prop where
  co : Nat.Coprime (m*n) (p*p)
  odd : 2<p
  cap : Cap (m*p) (n*p) f
  size : m*(p+1)≤Fintype.card I+d
  enough : d+3≤p+1

variable [NeZero m] (h:Multi m n p d f)
include h
omit [NeZero m] in
theorem Multi.section (V:Finset I) (line:∀ i∈V, ∀ j∈V, ∀ l∈V, Line m (n) (f i) (f j) (f l)) :
    V.card≤p+1 ∧ (3≤V.card → Arc (V.image (projection p f)) ∧
        (V.image (projection p f)).card=V.card) :=
  plane_slice h.co (Tree.prime p) (plane_upper _ (Tree.prime p) h.odd)
    f h.cap V line

omit [NeZero m] in
theorem Multi.column (c:M) : (stripe f c).card≤p+1 ∧ (3≤(stripe f c).card →
    Arc (scene p f c) ∧ (scene p f c).card=(stripe f c).card) := by
  apply h.section
  intro i hi j hj l hl
  have eq (z) (hz:z∈stripe f c) : (f z).1 ≡ (f i).1 [ZMOD m] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp ((mem_part.mp hz).2.trans (mem_part.mp hi).2.symm)
  exact ⟨(f j).2-(f i).2,(f l).2-(f i).2,0,1,by simpa using (eq _ hj).sub_right (f i).1,
    by simp,by simpa using (eq _ hl).sub_right (f i).1,by simp⟩

omit h [Fact p.Prime] [Fintype I] in
theorem lost_multi (V:Finset I) (w:I→M) (many:m*(p+1)≤V.card+d)
    (small:∀ x,(part V w x).card≤p+1) (x:M) :
    p+1≤(part V w x).card+d := by
  have b := sum_le_card_nsmul (univ.erase x) (fun u => (part V w u).card) (p+1) (fun u _ => small u)
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card,smul_eq_mul] at b
  have u := add_sum_erase univ (fun e => (part V w e).card) (mem_univ x)
  rw [total] at u
  have eq : m*(p+1)=(m-1)*(p+1)+(p+1) := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (NeZero.pos m)]
  omega

theorem Multi.rows (c:M) : Arc (scene p f c) ∧ (scene p f c).card=(stripe f c).card ∧
    p+1≤(stripe f c).card+d := by
  have a := lost_multi (p:=p) (d:=d) univ (base m f) (by rw [card_univ];exact h.size)
    (fun x => (h.column x).1) c
  change p+1≤(stripe f c).card+d at a
  obtain ⟨b,t⟩ := (h.column c).2 (by have := h.enough;omega)
  exact ⟨b,t,a⟩

end Torus.Near
