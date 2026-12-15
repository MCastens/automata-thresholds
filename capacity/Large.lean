import Capacity
namespace Large
open Capacity
variable {Q A : Type} {δ : A → Q → Q} {S H : List Q} {h : Nat}
theorem card {l r : List Q} (nd : l.Nodup) (sub : l ⊆ r) : l.length ≤ r.length := by
  classical
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    have hr := sub (List.mem_cons_self ..)
    obtain ⟨out,ndl⟩ := List.nodup_cons.mp nd
    have bound := ih (r:=r.erase x) ndl (by
      intro y hy
      exact List.mem_erase_of_ne (show y ≠ x by intro e; subst y; contradiction) |>.mpr
        (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hr] at bound
    have pos : 0 < r.length := by cases r <;> simp_all
    simp; omega

def reach (δ : A → Q → Q) (S : List Q) (i : Nat) (z : Q) :=
  ∃ w : List A, w.length ≤ i ∧ ∃ x ∈ S, run δ w x = z

theorem stepReach {i : Nat} {z : Q} (r : reach δ S i z) (a : A) :
    reach δ S (i+1) (δ a z) := by
  obtain ⟨w,hw,x,hx,rfl⟩ := r
  exact ⟨w++[a],by simp; omega,x,hx,by simp [run,List.foldl_append]⟩

theorem growth (sc : Strong δ) (ne : S ≠ []) (cover : ∀ x, x ∈ S ∨ x ∈ H)
    :
    ∀ i, i ≤ H.length → ∀ w, ¬reach δ S i w →
      ∃ l : List Q, l.Nodup ∧ l ⊆ H ∧ l.length = i ∧ ∀ x ∈ l, reach δ S i x ∧ x ∉ S := by
    classical
    intro i
    induction i with
    | zero => exact fun _ _ _ => ⟨[],by simp⟩
    | succ i ih =>
      intro hi w hw
      have mono : ∀ x, reach δ S i x → reach δ S (i+1) x := by
        rintro x ⟨v,hv,e⟩; exact ⟨v,by omega,e⟩
      have hw0 : ¬reach δ S i w := fun g => hw (mono w g)
      obtain ⟨l,nd,sub,len,ok⟩ := ih (by omega) w hw0
      have extra : ∃ y, reach δ S (i+1) y ∧ ¬reach δ S i y := by
        apply Classical.byContradiction; intro bad
        have cl : ∀ y, reach δ S i y → ∀ a, reach δ S i (δ a y) := by
          intro y hy a
          exact Classical.byContradiction (fun t => bad ⟨_,stepReach hy a,t⟩)
        have loop : ∀ v : List A, ∀ y, reach δ S i y → reach δ S i (run δ v y) := by
          intro v; induction v with
          | nil => exact fun _ g => g
          | cons a v hv => exact fun y hy => hv _ (cl _ hy a)
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil S ne
        obtain ⟨v,rfl⟩ := sc x w
        exact hw0 (loop v x ⟨[],by simp,x,hx,rfl⟩)
      obtain ⟨y,hy,ny⟩ := extra
      have ns : y ∉ S := fun g => ny ⟨[],by simp,y,g,rfl⟩
      refine ⟨y::l,List.nodup_cons.mpr ⟨fun g => ny (ok _ g).1,nd⟩,?_,by simp [len],?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl|g
        · exact (cover _).resolve_left ns
        · exact sub g
      · intro x hx; rcases List.mem_cons.mp hx with rfl|g
        · exact ⟨hy,ns⟩
        · exact ⟨mono _ (ok _ g).1,(ok _ g).2⟩
theorem reachAll (sc : Strong δ) (ne : S ≠ []) (cover : ∀ x, x ∈ S ∨ x ∈ H)
    (z : Q) : reach δ S H.length z := by
  classical
  have grow := growth sc ne cover
  apply Classical.byContradiction; intro bad
  obtain ⟨l,nd,sub,len,ok⟩ := grow H.length (by omega) z bad
  have ns : z ∉ S := fun g => bad ⟨[],by simp,z,g,rfl⟩
  have bd := card (l:=z::l) (r:=H) (List.nodup_cons.mpr ⟨fun g => bad (ok _ g).1,nd⟩) (by
    intro x hx; rcases List.mem_cons.mp hx with rfl|g
    · exact (cover _).resolve_left ns
    · exact sub g)
  simp [len] at bd
  omega


theorem early (sc : Strong δ) (ne : S ≠ []) (cover : ∀ x, x ∈ S ∨ x ∈ H)
    (z y : Q) (pos : 0 < H.length) (late : ¬reach δ S (H.length-1) z)
    (diff : y ≠ z) : reach δ S (H.length-1) y := by
  classical
  apply Classical.byContradiction; intro bad
  obtain ⟨l,nd,sub,len,ok⟩ := growth sc ne cover (H.length-1) (by omega) z late
  have hz := (cover z).resolve_left (fun g => late ⟨[],by simp,z,g,rfl⟩)
  have hy := (cover y).resolve_left (fun g => bad ⟨[],by simp,y,g,rfl⟩)
  have nz : z ∉ l := fun g => late (ok _ g).1
  have ny : y ∉ l := fun g => bad (ok _ g).1
  have bd := card (l:=y::z::l) (r:=H) (by simp [diff,ny,nz,nd]) (by
    intro x hx; simp at hx; rcases hx with rfl|rfl|g
    · exact hy
    · exact hz
    · exact sub g)
  simp [len] at bd; omega

def sep (p : Q → Q) (S : List Q) (f : Q → Q) :=
  ∀ x ∈ S, ∀ y ∈ S, p (f x) = p (f y) → x = y

theorem onto {p f : Q → Q} (nd : S.Nodup) (cl : ∀ x, p x ∈ S) (inj : sep p S f)
    (r : Q) (hr : r ∈ S) : ∃ y ∈ S, p (f y) = r := by
  have nd' : (S.map (fun x => p (f x))).Nodup := by
    clear hr cl
    induction S with
    | nil => simp
    | cons x s ih =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      rw [List.map_cons,List.nodup_cons]
      constructor
      · intro h
        obtain ⟨y,hy,e⟩ := List.mem_map.mp h
        exact out ((inj y (by simp [hy]) x (by simp) e) ▸ hy)
      · exact ih nd (fun i hi j hj => inj i (by simp [hi]) j (by simp [hj]))
  by_cases g : r ∈ S.map (fun x => p (f x))
  · exact List.mem_map.mp g
  have bd := card (List.nodup_cons.mpr ⟨g,nd'⟩) (r:=S) (by
    intro x hx; rcases List.mem_cons.mp hx with rfl|a
    · exact hr
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp a; exact cl _)
  simp at bd; omega

-- p collapses B onto its representative b and fixes every other state.
theorem large (sc : Strong δ) (sync : Reset δ) (cover : ∀ x, x ∈ S ∨ x ∈ H)
    (nd : S.Nodup) (b : Q) (hb : b ∈ S) (other : ∃ r ∈ S, r ≠ b)
    (p : Q → Q) (cl : ∀ x, p x ∈ S) (fixp : ∀ x ∈ S, p x = x)
    (single : ∀ x, p x ≠ b → p x = x)
    (m3 : 3 ≤ H.length) (h3 : 3 ≤ h)
    (pair : ∀ x y, p x = b → p y = b → x ≠ y →
      ∃ v : List A, v.length ≤ h ∧ run δ v x = run δ v y) :
    ∃ w : List A, compress δ S w ∧ w.length ≤ H.length+h := by
  classical
  apply Classical.byContradiction
  intro bad
  have inj : ∀ w : List A, w.length ≤ H.length → sep p S (run δ w) := by
    intro w hw x hx y hy eq
    apply Classical.byContradiction
    intro ne
    have direct : run δ w x ≠ run δ w y :=
      fun e => bad ⟨w,⟨x,hx,y,hy,ne,e⟩,by omega⟩
    have bx : p (run δ w x) = b := by
      apply Classical.byContradiction; intro g
      exact direct ((single _ g).symm.trans (eq.trans (single _ (eq ▸ g))))
    obtain ⟨v,hv,hit⟩ := pair _ _ bx (eq.symm.trans bx) direct
    exact bad ⟨w++v,⟨x,hx,y,hy,ne,by simpa only [run,List.foldl_append] using hit⟩,by simp;omega⟩
  have together (x r : Q) (bx : p x = b) (hr : r ∈ S) (nr : r ≠ b)
      (w : List A) (hw : w.length ≤ H.length) (i : Q) (hi : i ∈ S) (e : run δ w i = x) :
      ∃ j ∈ S, i ≠ j ∧ run δ w j = r := by
    obtain ⟨j,hj,g⟩ := onto nd cl (inj w hw) _ hr
    refine ⟨j,hj,?_,(single _ (fun z => nr (g.symm.trans z))).symm.trans g⟩
    intro eq; subst j; rw [e,bx] at g;exact nr g.symm
  have normal (x : Q) (bx : p x = b) (small : reach δ S (H.length-1) x) (a : A) :
      p (δ a x) = p (δ a b) := by
    obtain ⟨w,hw,i,hi,e⟩ := small
    obtain ⟨r,hr,er⟩ := onto nd cl (inj [a] (by simp;omega)) _ (cl (δ a x))
    change p (δ a r) = _ at er
    by_cases nr : r = b
    · rwa [nr,eq_comm] at er
    obtain ⟨j,hj,ne,g⟩ := together x r bx hr nr w (by omega) i hi e
    exact (ne (inj (w++[a]) (by simp;omega) i hi j hj (by
      simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
      rw [e,g,er]))).elim
  have split : ∃ z a, p z = b ∧ p (δ a z) ≠ p (δ a b) := by
    apply Classical.byContradiction; intro all
    have perm (a : A) (x : Q) : p (δ a x) = p (δ a (p x)) := by
      by_cases h : p x = b
      · rw [h]; exact Classical.byContradiction (fun f => all ⟨x,a,h,f⟩)
      · rw [single x h]
    have back (w : List A) (x y : Q) (eq : p (run δ w x) = p (run δ w y)) :
        p x = p y := by
      induction w generalizing x y with
      | nil => exact eq
      | cons a w ih =>
        have e := ih (δ a x) (δ a y) eq
        rw [perm a x,perm a y] at e
        exact inj [a] (by simp;omega) _ (cl x) _ (cl y) e
    obtain ⟨w,y,g⟩ := sync
    obtain ⟨r,hr,nr⟩ := other
    have e := back w r b (by rw [g,g])
    exact nr (by rwa [fixp r hr,fixp b hb] at e)
  obtain ⟨z,f,bz,active⟩ := split
  have neS : S ≠ [] := by intro g; rw [g] at hb; contradiction
  have late : ¬reach δ S (H.length-1) z := fun hz => active (normal z bz hz f)
  obtain ⟨w,hw,i,hi,wi⟩ := reachAll sc neS cover z
  have same (a : A) (x y : Q) (bx : p x = b) (by' : p y = b)
      (nx : x ≠ z) (ny : y ≠ z) (out : p (δ a b) ≠ b) : δ a x = δ a y := by
    have ex := normal x bx (early sc neS cover z x (by omega) late nx) a
    have ey := normal y by' (early sc neS cover z y (by omega) late ny) a
    exact (single _ (ex.symm ▸ out)).symm.trans (ex.trans (ey.symm.trans
        (single _ (fun g => out (ey.symm.trans g)))))
  have act (a : A) (ha : p (δ a z) ≠ p (δ a b)) :
      δ a z = z ∧ p (δ a b) ≠ b ∧
      ∃ r ∈ S, r ≠ b ∧ p (δ a r) = b := by
    obtain ⟨r,hr,e⟩ := onto nd cl (inj [a] (by simp;omega)) _ (cl (δ a z))
    change p (δ a r) = p (δ a z) at e
    have nr : r ≠ b := by intro q;subst r;exact ha e.symm
    obtain ⟨j,hj,ne,wj⟩ := together z r bz hr nr w hw i hi wi
    have no : ∀ v : List A, v.length ≤ 2 → run δ v (δ a z) ≠ run δ v (δ a r) := by
      intro v hv q
      apply bad
      refine ⟨w++[a]++v,⟨i,hi,j,hj,ne,?_⟩,by simp;omega⟩
      unfold run at *
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,wi,wj]; exact q
    have inside : p (δ a z) = b := by
      apply Classical.byContradiction;intro out
      exact no [] (by simp) ((single _ out).symm.trans (e.symm.trans
        (single _ (fun t => out (e.symm.trans t)))))
    have out : p (δ a b) ≠ b := fun g => ha (inside.trans g.symm)
    have far : δ a r ≠ z := by
      intro eq
      exact late ⟨[a],by simp;omega,r,hr,eq⟩
    refine ⟨?_,out,r,hr,nr,e.trans inside⟩
    exact Classical.byContradiction (fun nz => no [a] (by simp)
      (same a _ _ inside (e.trans inside) nz far out))
  obtain ⟨fz,fo,r,hr,nr,fr⟩ := act f active
  obtain ⟨j,hj,ne,wj⟩ := together z r bz hr nr w hw i hi wi
  have move : ∃ g, δ g z ≠ z := by
    apply Classical.byContradiction; intro no
    have fixed : ∀ a, δ a z = z := fun a => Classical.byContradiction (fun t => no ⟨a,t⟩)
    obtain ⟨u,hu⟩ := sc z r
    have stay : run δ u z = z := by
      clear hu; induction u with
      | nil => rfl
      | cons a v ih => change run δ v (δ a z) = z; rwa [fixed]
    exact nr ((fixp r hr).symm.trans (by rw [←hu,stay,bz]))
  obtain ⟨g,gm⟩ := move
  have reg : p (δ g z) = p (δ g b) := Classical.byContradiction fun h => gm (act g h).1
  have far : δ f r ≠ z := fun e => late ⟨[f],by simp;omega,r,hr,e⟩
  have rg := normal _ fr (early sc neS cover z _ (by omega) late far) g
  have eq : δ f (δ g z) = δ f (δ g (δ f r)) := by
    by_cases q : p (δ g b) = b
    · apply same f _ _ (reg.trans q) (rg.trans q) gm _ fo
      intro e
      exact late ⟨[f,g],by simp;omega,r,hr,e⟩
    · have gg := (single _ (fun t => q (reg.symm.trans t))).symm.trans
        (reg.trans (rg.symm.trans (single _ (fun t => q (rg.symm.trans t)))))
      rw [gg]
  apply bad
  refine ⟨w++[f,g,f],⟨i,hi,j,hj,ne,?_⟩,by simp;omega⟩
  unfold run at *
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,wi,wj,fz,eq]
#print axioms large

-- No reachability condition on S. H is any list covering the omitted states.
theorem oneClique (sc : Strong δ) (sync : Reset δ) (cover : ∀ x, x ∈ S ∨ x ∈ H)
    (nd : S.Nodup) (sz : 2 ≤ S.length)
    (m3 : 3 ≤ H.length) (h3 : 3 ≤ h)
    (B : List Q) (nb : B.Nodup) (big : H.length < B.length)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      ∃ v : List A, v.length ≤ h ∧ run δ v x = run δ v y) :
    ∃ w : List A, compress δ S w ∧ w.length ≤ H.length+h := by
  classical
  have ex : ∃ b ∈ B, b ∈ S := by
    apply Classical.byContradiction; intro no
    have sub : B ⊆ H := by
      intro x hx; exact (cover x).resolve_left (fun g => no ⟨x,hx,g⟩)
    have := card nb sub
    omega
  obtain ⟨b,bb,hb⟩ := ex
  by_cases two : ∃ y ∈ B, y ∈ S ∧ y ≠ b
  · obtain ⟨y,by',hy,ny⟩ := two
    obtain ⟨w,hw,g⟩ := pair y by' b bb ny
    exact ⟨w,⟨y,hy,b,hb,ny,g⟩,by omega⟩
  have sub : B.erase b ⊆ H := by
    intro x hx
    have xb := List.mem_of_mem_erase hx
    have ne : x ≠ b := by intro g; subst x; exact (List.Nodup.not_mem_erase nb) hx
    exact (cover x).resolve_left (fun g => two ⟨x,xb,g,ne⟩)
  have outside : ∀ x, x ∉ B → x ∈ S := by
    intro x out
    apply (cover x).resolve_right
    intro g
    have bd := card (l:=x::B.erase b) (r:=H)
      (List.nodup_cons.mpr ⟨fun m => out (List.mem_of_mem_erase m),nb.erase b⟩) (by
        intro y hy; rcases List.mem_cons.mp hy with rfl|a
        · exact g
        · exact sub a)
    rw [List.length_cons,List.length_erase_of_mem bb] at bd;omega
  have other : ∃ r ∈ S, r ≠ b := by
    apply Classical.byContradiction; intro no
    have bd := card (r:=[b]) nd (by
      intro x hx; have e : x = b := Classical.byContradiction (fun g => no ⟨x,hx,g⟩)
      simp [e])
    simp at bd;omega
  let p := fun x => if x ∈ B then b else x
  have inside : ∀ x, p x = b → x ∈ B := by
    intro x e; unfold p at e; split at e
    · assumption
    · exact e.symm ▸ bb
  apply large sc sync cover nd b hb other p _ _ _ m3 h3
  · intro x y ex ey;exact pair x (inside x ex) y (inside y ey)
  · intro x;unfold p; split
    · exact hb
    · exact outside x (by assumption)
  · intro x hx;unfold p;split
    next g => exact Eq.symm (Classical.byContradiction (fun ne => two ⟨x,g,hx,ne⟩))
    next => rfl
  · intro x g;unfold p at *; split at g
    · contradiction
    next out => simp [out]

#print axioms oneClique

theorem threeM (sc : Strong δ) (sync : Reset δ) (cover : ∀ x, x ∈ S ∨ x ∈ H)
    (nd : S.Nodup) (sz : 2 ≤ S.length) (m3 : 3 ≤ H.length)
    (B : List Q) (nb : B.Nodup) (big : H.length < B.length)
    (pair : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      ∃ v : List A, v.length ≤ 2*H.length-1 ∧ run δ v x = run δ v y) :
    ∃ w : List A, compress δ S w ∧ w.length ≤ 3*H.length-1 := by
  obtain ⟨w,hw,b⟩ := oneClique sc sync cover nd sz m3 (h:=2*H.length-1)
    (by omega) B nb big pair
  exact ⟨w,hw,by omega⟩
#print axioms threeM
