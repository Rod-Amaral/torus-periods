import TorusFiveArborOrbitRayBrookWord
namespace Torus.Duplex.Ridge.Brook
set_option maxRecDepth 8000
open Rivulet
open Finset Dawn
open scoped Classical Pointwise
noncomputable section
variable {K m n h k d q:ℕ} [Fact q.Prime]
local notation "F" => ZMod q

variable {f g h:G q} {x y z a b c e:ZMod q} {p r s:Pt q}

variable {B T:Finset (G q)}


theorem fibers {α β:Type} [DecidableEq β] (A:Finset α) (W:Finset β) (f:α→β)
    (I:∀x∈A,f x∈W) (N:∀g∈W,(A.filter (fun x=>f x=g)).card≤n):
    A.card≤W.card*n:=by
  have E:=sum_card_fiberwise_eq_card_filter A W f
  rw [filter_true_of_mem I] at E
  rw [←E,←smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ N

theorem word_fiber (W:Finset (F×F×F))
    (V:∀p∈W,p.2.1≠0) (A:act g none≠none) (h:G q):
    (W.filter (fun p=>word g p=h)).card≤2:=by
  let R:=W.filter (fun p=>word g p=h)
  by_cases E:R.Nonempty
  · obtain ⟨⟨x,y,z⟩,J⟩:=E
    let T:Finset F:={y,-y}
    have C:T.card≤2:=by
      unfold T
      exact (card_insert_le _ _).trans (by simp)
    refine le_trans (card_le_card_of_injOn (fun p:F×F×F=>p.2.1) ?_ ?_) C
    · rintro ⟨a,b,c⟩ I
      have P:=word_eq A (V _ (mem_filter.mp I).1) (V _ (mem_filter.mp J).1)
        ((mem_filter.mp I).2.trans (mem_filter.mp J).2.symm)
      simp [T,P]
    rintro ⟨a,b,c⟩ I ⟨a',b',c'⟩ J E
    change b=b' at E
    subst b'
    obtain ⟨U,D⟩:=word_injective A (V _ (mem_filter.mp I).1)
      ((mem_filter.mp I).2.trans (mem_filter.mp J).2.symm)
    rw [U,D]
  change R.card≤2
  rw [not_nonempty_iff_eq_empty.mp E,card_empty]
  omega

theorem Strong.words (L:Strong B K) (n:ℕ) (S:Finset F) (R:∀x∈S,trn x∈B^n):
    S.card*((S.erase 0).card*S.card)≤(B^(n+(1+n+1)+n)).card*2:=by
  let W:=S×ˢ(S.erase 0)×ˢS
  have E:W.card=S.card*((S.erase 0).card*S.card):=by simp only [W,card_product]
  obtain ⟨g,I,N⟩:=L.move none
  have H:g∈B^1:=by rwa [pow_one]
  rw [←E]
  apply fibers W (B^(n+(1+n+1)+n)) (word g)
  · rintro ⟨x,y,z⟩ J
    obtain ⟨X,V⟩:=mem_product.mp J
    obtain ⟨Y,Z⟩:=mem_product.mp V
    have Q:=power_mul (B:=B) (m:=n+(1+n+1)) (n:=n) (power_mul (B:=B) (m:=n) (n:=1+n+1) (R x X) (L.conjugate (m:=1) (n:=n) H (R y (mem_erase.mp Y).2))) (R z Z)
    exact Q
  intro h _
  exact word_fiber W (fun _ J=>(mem_erase.mp (mem_product.mp (mem_product.mp J).2).1).1) N h

end
end Torus.Duplex.Ridge.Brook
