import TorusFiveFuseFar
namespace Torus.Pencil.Fuse
open Finset

open Torus.Tree
variable {z:ℕ→ℤ} {p q:ℤ} {a b i j k l u v w r:K} {x y d h:ℕ}

theorem promote (D:Double z a p u) (cap:FitsSlots 3 4 4 z)
    (C:k∈bucket z a p i j 0) (n:k≠l) (hd:d=1 ∨ d=2)
    (h:(3:ℤ)^(3+d)∣z (addr a i j l)-z (addr a i j k)):
    (3:ℤ)^(3+(d+1))∣z (addr a i j l)-z (addr a i j k):=by
  obtain ⟨Y,hY⟩:=h
  have E:(addr a i j l:ℤ)-addr a i j k=3^3*((l.val:ℤ)-k.val):=by
    simp only [addr,put,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  have V:(((l.val:ℤ)-k.val:ℤ):K)≠0:=by simpa using sub_ne_zero.mpr n.symm
  have U:(Y:K)=0:=by
      have U':=earns (by decide:3<4) E V hY (div_mul_cancel₀ _ V).symm
      by_contra v
      have L {t:ℕ}:=exclude (t:=t) cap (lt a i j k) (lt a i j l) U' (by omega) (Or.inl (div_ne_zero v V))
      obtain ⟨t,t1,t2,t3⟩:∃t:ℕ,t<81 ∧ t≠addr a i j l ∧
          0<power z (addr a i j k) t d ((Y:K)/(((l.val:ℤ)-k.val:ℤ):K)):=by
        rcases hd with rfl|rfl
        · exact far1 D C l (div_ne_zero v V)
        · exact far2 D C l (div_ne_zero v V)
      exact t3.ne' (L t1 t2)
  rw [hY,←add_assoc,pow_succ]
  exact mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mp U)

theorem takeDigit (A:ℤ) : ∃i:K,∃t:ℤ,A=i.val+3*t:=by
  refine ⟨A,?_⟩
  have g:A ≡ (A:K).val [ZMOD 3]:=by
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff];simp
  obtain ⟨t,h⟩:=Int.modEq_iff_dvd.mp g.symm
  exact ⟨t,by linear_combination h⟩

theorem picks (D:Double z a p u) (cap:FitsSlots 3 4 4 z) (i j:K):
    ∃ (f:Bool→K) (s t:K) (w:Bool→ℤ), f false≠f true ∧
    ∀h,z (addr a i j (f h))=p+81*s.val+243*t.val+729*w h:=by
  obtain ⟨k,c,l,e,n⟩:=one_lt_card.mp (show 1 < #(bucket z a p i j 0) by rw [D.many];decide)
  obtain ⟨X,V⟩:=plain c
  obtain ⟨Y,W⟩:=plain e
  have Q:(3:ℤ)^(3+1)∣z (addr a i j l)-z (addr a i j k):=by
    rw [V,W];exact ⟨Y-X,by ring⟩
  have U:=promote D cap c n (Or.inl rfl) Q
  obtain ⟨b,hb⟩:=promote D cap c n (Or.inr rfl) U
  obtain ⟨s,d,hd⟩:=takeDigit X
  obtain ⟨t,g,hg⟩:=takeDigit d
  refine ⟨fun h=>if h then l else k,s,t,fun h=>if h then g+b else g,n,?_⟩
  intro h
  cases h
  · simp only [Bool.false_eq_true,ite_false,V,hd,hg];ring
  · simp only [ite_true]
    linear_combination hb+V+81*hd+243*hg

theorem toGroup (D:Double z a p u) (cap:FitsSlots 3 4 4 z) :
    Nonempty (Group z a p):=by
  choose f s t w e h using picks D cap
  exact ⟨⟨f,e,s,t,w,h⟩⟩

#print axioms toGroup

end Torus.Pencil.Fuse
