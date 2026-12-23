import TorusFiveInterleaveWord
namespace Torus.Interleave
open Digits
variable {a p k t j x y z r s n e g v w : ℕ} {f:ℕ → ℤ}

def Tail (p n:ℕ) (f:ℕ → ℤ) := ∀ r s w:ℕ, r<p → s<p → w<p → r≠s → r≠w → s≠w →
  ¬Flat (↑p) (↑n) ((r:ℤ),f r) ((s:ℤ),f s) ((w:ℤ),f w)

theorem agree_word (hr:r<p) (hs:s<p)
    (u:lockstep (t+1) x y z r s) (L:lineWord p n (t+1) x y z r s w f)
    (eq:x%2=y%2) : x%2=z%2 := by
  by_contra ne
  have dxy : (2:ℤ)^1 ∣ (y:ℤ)-x := (mod_nat (p:=2) (k:=1)).mpr eq
  exact ne (mod_nat (p:=2) (k:=1) |>.mp (u (force hr hs L eq ne) 1 (by omega) dxy).2)

theorem sync (hr:r<p) (hs:s<p) (hw:w<p)
    (u:lockstep (t+1) x y z r s) (v:lockstep (t+1) y z x s w) (g:lockstep (t+1) z x y w r)
    (L:lineWord p n (t+1) x y z r s w f) : x%2=y%2 ∧ x%2=z%2 := by
  have a := agree_word hr hs u L
  have b := agree_word hs hw v (w:=r) (f:=f) (n:=n) (Flat.rotate L)
  have c := agree_word hw hr g (w:=s) (f:=f) (n:=n) (Flat.rotate (Flat.rotate L))
  omega

theorem suffix (hr:r<p) (hs:s<p) (hw:w<p)
    (u:lockstep t x y z r s) (v:lockstep t y z x s w) (g:lockstep t z x y w r)
    (L:lineWord p n t x y z r s w f) :
    (2:ℤ)^t ∣ (y:ℤ)-x ∧ r≠s ∧ r≠w ∧ s≠w ∧
    Flat (↑p) (↑n) ((r:ℤ),f r) ((s:ℤ),f s) ((w:ℤ),f w) := by
  induction t generalizing x y z with
  | zero =>
    have ne {i j c d h:ℕ} (a:lockstep 0 c d h i j) : i≠j :=
      fun q => (Nat.lt_irrefl _) (a q 0 le_rfl (by simp)).1
    exact ⟨by simp,ne u,(ne g).symm,ne v,by simpa [lineWord,word,expand] using L⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := sync hr hs hw u v g L
    have c := a.symm.trans b
    obtain ⟨lo,rest⟩ := ih (unpack u a b) (unpack v c a.symm) (unpack g b.symm c.symm)
      (shed (by omega) L a b)
    exact ⟨merge a lo,rest⟩

theorem binary_tail (large:p≤2^t) : Tail p (p^t) (fun r => expand p r 0 t) := by
  intro r s w hr hs hw rs rw sw H
  have L : lineWord p 1 t r s w r s w (fun _ => 0) := by
    simpa [lineWord,word] using H
  have u := suffix hr hs hw (fun e => (rs e).elim) (fun e => (sw e).elim) (fun e => (rw e.symm).elim) L
  exact u.2.1 ((mod_nat.mp u.1).eq_of_lt_of_lt (hr.trans_le large) (hs.trans_le large))

#print axioms suffix
#print axioms binary_tail
end Torus.Interleave
