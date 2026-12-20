import TorusFiveComplete

/-! No second block can use the third digit of a complete row. -/
namespace Torus.Five.Profile.Sheet
open Torus.Pencil Torus.Tree Finset
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {T : Data} (P : Sheet T) {x y i j k c h s : K} {u v : I}

variable {b z : K}

theorem seen (ht : Valid T) (x h : K) : ((P.block x).slants h).Nonempty := by
  obtain ⟨c,ne,hc⟩ := P.changes ht (x+1) h
  exact ⟨_,P.see (by simp : x+1 ≠ x) hc ne⟩

theorem finish (ht : Valid T) (p : ∀ k, (P.block x).val i k=h) :
    ∃ b z, (P.block x).Complete h b z i :=
  (P.block x).complete ht p (P.varied ht x h) (P.seen ht x h)

theorem private_row (ht : Valid T) (p : (P.block x).Complete h b z i) :
    P.exclusive x h := by
  intro v diff eq
  let G := P.block x
  let r := dropDigit (P.Z v) h
  have E : P.Z v=rep h+5*r := Torus.Five.digits eq
  apply p.reject ht (s:=((r:K)-b)/((v.val:K)-x))
  intro k
  let u := (v.val:ℤ)-(G.idx i k).val
  have e : (u:K)=(v.val:K)-x := by
    unfold u
    rw [G.loc]
    simp [G,block,show (5:K) = 0 by decide]
  have un : (u:K) ≠ 0 := by rw [e];exact sub_ne_zero.mpr diff
  have out : ¬ (25:ℤ) ∣ u := by
    rintro ⟨w,hw⟩
    exact un (by rw [hw];simp [show (25:K) = 0 by decide])
  apply cover (d:=3) (j:=0) (v:=r-G.tail i h k) out (by simp [u]) _ un
  · rw [e,Int.cast_sub,div_mul_cancel₀ _ (sub_ne_zero.mpr diff),p.fourth k (p.all k)]
  rw [P.code,G.code,G.suffix (p.all k),E]
  change P.a+25*(rep h+5*r)-(P.a+5^(0+2)*(rep h+5*G.tail i h k))=_
  ring

#print axioms private_row
end Torus.Five.Profile.Sheet
