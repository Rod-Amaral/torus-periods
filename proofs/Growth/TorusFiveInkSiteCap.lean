import TorusFiveInkTie
namespace Torus.Duplex.Gem
open Digits Mix Ovals Finset
variable {a b d n t u v:ℕ}

variable {l m:Fin t} {P Q R:Site} {W:Kit t d a b}

theorem Kit.same (M:Flat 13 (13^(b+1):ℕ) (W.east l P) (W.east l Q) (W.east m R))
    (p:P.2≠Q.2) (e:W.key l P.1=W.key l Q.1) :
    l=m ∧ W.key l P.1=W.key m R.1 := by
  unfold Kit.east at M
  rw [←e] at M
  have E:=code (by decide:Nat.Prime 13) (Nat.le_succ _) M p
  refine ⟨?_,E⟩
  have X:=congrArg Fin.val E
  apply Fin.ext
  unfold Kit.key at X
  split_ifs at X <;> simp only at X <;> omega

theorem Kit.slide (M:Flat 13 (13^(b+1):ℕ) (W.east l P) (W.east l Q) (W.east l R))
    (pq:P≠Q) (pr:P≠R) (qr:Q≠R) (hd:¬l.val<d) :
    P.1≠Q.1 := by
  intro E
  have H:=Kit.same M (fun e=>pq (Prod.ext E e)) (by rw [E])
  have X:=congrArg Fin.val H.2
  have W':P.1=R.1:=by
    unfold Kit.key at X
    split_ifs at X <;> simp only at X <;> omega
  unfold Kit.east at M
  rw [←H.2,←E] at M
  simp only [paint,ite_eq_right hd] at M
  exact plain _ _ _ (fun h=>pq (Prod.ext E h)) (fun h=>pr (Prod.ext W' h))
    (fun h=>qr (Prod.ext (E.symm.trans W') h)) (high M)

theorem Kit.local_ok (L:Flat 2 (2^(a+2):ℕ) (W.west l P) (W.west l Q) (W.west l R))
    (M:Flat 13 (13^(b+1):ℕ) (W.east l P) (W.east l Q) (W.east l R))
    (pq:P≠Q) (pr:P≠R) (qr:Q≠R) : False := by
  by_cases hd:l.val<d
  · have H:=Kit.allowed L hd
    have I:=Kit.allowed L.rotate hd
    have J:=Kit.allowed L.rotate.rotate hd
    unfold Kit.east at M
    have E (x:Fin 2) : W.key l x=W.key l 0:=by
      apply Fin.ext
      simp [Kit.key,hd]
    simp only [E,paint,ite_eq_left hd] at M
    exact tiny _ _ _ pq pr qr H I J (high M)
  have f:=Kit.slide M pq pr qr hd
  have g:=Kit.slide M.rotate qr pq.symm pr.symm hd
  have h:=Kit.slide M.rotate.rotate pr.symm qr.symm pq hd
  omega

theorem Kit.coin (L:Flat 2 (2^(a+2):ℕ) (W.west l P) (W.west l Q) (W.west m R))
    (M:Flat 13 (13^(b+1):ℕ) (W.east l P) (W.east l Q) (W.east m R))
    (pq:P≠Q) : l=m := by
  by_cases e:P.2=Q.2
  · exact (Kit.held L (fun h=>pq (Prod.ext h e)) (by simp [special,e])).1
  by_cases hd:l.val<d
  · apply (Kit.same M e _).1
    apply Fin.ext
    simp [Kit.key,hd]
  by_cases f:P.1=Q.1
  · exact (Kit.same M e (by rw [f])).1
  exact (Kit.held L f (by simp [special,hd])).1

theorem Kit.apart (W:Kit t d a b) (i j k:Fin t × Site)
    (L:Flat 2 (2^(a+2):ℕ) (W.west i.1 i.2) (W.west j.1 j.2) (W.west k.1 k.2))
    (M:Flat 13 (13^(b+1):ℕ) (W.east i.1 i.2) (W.east j.1 j.2) (W.east k.1 k.2))
    (ij:i≠j) (ik:i≠k) (jk:j≠k) : i.1≠j.1 := by
  rcases i with ⟨l,P⟩
  rcases j with ⟨m,Q⟩
  rcases k with ⟨n,R⟩
  change l≠m
  rintro rfl
  have pq:P≠Q:=fun e=>ij (Prod.ext rfl e)
  have E:l=n:=Kit.coin L M pq
  subst n
  exact Kit.local_ok L M pq (fun h=>ik (Prod.ext rfl h)) (fun h=>jk (Prod.ext rfl h))

#print axioms Kit.apart

end Torus.Duplex.Gem
