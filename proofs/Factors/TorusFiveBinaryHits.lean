import TorusFiveBinaryMasks
import TorusFiveBinaryNorm16

namespace Torus.BinaryThree.Test16

def Hit (f : ℕ → ℕ) (i k : ℕ) := (bits i (f i)).testBit k = true

theorem extract {x y k : ℕ} (h : (bits x y).testBit k = true) :
    ∃ t < 16, rayL x y t=k ∨ rayS x y t=k := by
  let c (t m : ℕ) := 2^(rayL x y t) ||| 2^(rayS x y t) ||| m
  have a (s : List ℕ) (e : (s.foldr c 0).testBit k = true) :
      ∃ t ∈ s, rayL x y t=k ∨ rayS x y t=k := by
    induction s with
    | nil => simp at e
    | cons t s ih =>
      simp only [List.foldr,c,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at e
      rcases e with u|u
      · exact ⟨t,List.mem_cons_self,u⟩
      obtain ⟨v,hv,d⟩ := ih u
      exact ⟨v,List.mem_cons_of_mem _ hv,d⟩
  obtain ⟨t,ht,eq⟩ := a _ h
  exact ⟨t,List.mem_range.mp ht,eq⟩

theorem sameL {x y u v t k : ℕ} (ht : t<16) (e : rayL x y t=k) (h : (bits u v).testBit k=true) :
    (u+t*v)%16=(x+t*y)%16 := by
  obtain ⟨s,hs,g|g⟩ := extract h
  · unfold rayL at e g
    have d : s=t := by omega
    subst s;omega
  unfold rayL at e
  unfold rayS at g
  omega

theorem sameS {x y u v t k : ℕ} (ht : t<16) (e : rayS x y t=k) (h : (bits u v).testBit k=true) :
    (v+2*t*u)%32=(y+2*t*x)%32 := by
  obtain ⟨s,hs,g|g⟩ := extract h
  · unfold rayS at e
    unfold rayL at g
    omega
  unfold rayS at e g
  have d : s=t := by omega
  subst s;omega

theorem triple {f : ℕ → ℕ} {i j l k : ℕ} (a : Hit f i k) (b : Hit f j k) (c : Hit f l k) :
    Line 16 32 (point f i) (point f j) (point f l) := by
  obtain ⟨t,ht,e|e⟩ := extract a
  · have eq {z : ℕ} (h : Hit f z k) :
        (z:ℤ)-i ≡ ((f z:ℤ)-f i)*(-(t:ℤ)) [ZMOD (16:ℕ)] := by
      have g := congrArg (fun m : ℕ => (m:ℤ)) (sameL ht e h)
      simp only [Int.natCast_emod,Int.natCast_add,Int.natCast_mul] at g
      have diff : (z:ℤ)+t*f z ≡ (i:ℤ)+t*f i [ZMOD 16] := g
      rw [Int.modEq_iff_dvd] at diff ⊢
      convert diff using 1;ring
    exact ⟨(f j:ℤ)-f i,(f l:ℤ)-f i,-(t:ℤ),1,eq b,by simp [point],eq c,by simp [point]⟩
  have eq {z : ℕ} (h : Hit f z k) :
      (f z:ℤ)-f i ≡ ((z:ℤ)-i)*(-2*(t:ℤ)) [ZMOD (32:ℕ)] := by
    have g := congrArg (fun m : ℕ => (m:ℤ)) (sameS ht e h)
    simp only [Int.natCast_emod,Int.natCast_add,Int.natCast_mul] at g
    have diff : (f z:ℤ)+2*t*z ≡ (f i:ℤ)+2*t*i [ZMOD 32] := g
    rw [Int.modEq_iff_dvd] at diff ⊢
    convert diff using 1;ring
  exact ⟨(j:ℤ)-i,(l:ℤ)-i,1,-2*(t:ℤ),by simp [point],eq b,by simp [point],eq c⟩

#print axioms triple
end Torus.BinaryThree.Test16
