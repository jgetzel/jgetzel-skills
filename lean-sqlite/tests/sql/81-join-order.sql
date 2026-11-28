-- join order and access paths chosen by cost (where.c): the rows come out in sqlite3's order with no ORDER BY
CREATE TABLE a(id INTEGER PRIMARY KEY, x INTEGER, v TEXT);
CREATE TABLE b(id INTEGER PRIMARY KEY, x INTEGER, y INTEGER, w TEXT);
CREATE TABLE c(id INTEGER PRIMARY KEY, y INTEGER, z TEXT);
CREATE INDEX bx ON b(x);
CREATE INDEX cy ON c(y);
INSERT INTO a VALUES(1,3,'p'),(2,1,'q'),(3,2,'r'),(4,3,'s'),(5,NULL,'t');
INSERT INTO b VALUES(1,2,7,'b1'),(2,3,8,'b2'),(3,1,7,'b3'),(4,3,9,'b4'),(5,5,8,'b5');
INSERT INTO c VALUES(1,8,'c1'),(2,7,'c2'),(3,9,'c3'),(4,7,'c4'),(5,1,'c5');
-- an equality with the indexed column on either side
SELECT a.id, b.id FROM a, b WHERE b.x = a.x;
SELECT a.id, b.id FROM a, b WHERE a.x = b.x;
SELECT a.id, b.id, c.id FROM a JOIN b ON a.x = b.x JOIN c ON b.y = c.y;
SELECT a.id, b.id, c.id FROM c, b, a WHERE c.y = b.y AND b.x = a.x;
-- a range with the column on either side
SELECT id FROM b WHERE 2 < x;
SELECT id FROM b WHERE 3 >= x;
SELECT a.id, b.id FROM a, b WHERE b.x > a.x AND a.id < 3;
SELECT id FROM a WHERE 2 < id;
SELECT id FROM a WHERE 4 > id AND id >= 2;
-- the rowid on the right: the table read second, searched by rowid
SELECT a.id, c.id FROM a, c WHERE a.id = c.y;
SELECT a.id, c.id FROM c, a WHERE c.y = a.id;
-- a LEFT JOIN whose WHERE rejects its missing row is an inner join, and may be read first
SELECT a.id, b.id FROM a LEFT JOIN b ON b.x = a.x WHERE b.y > 7;
SELECT a.id, b.id FROM a LEFT JOIN b ON b.x = a.x WHERE b.y IS NULL;
SELECT a.id, b.id FROM a LEFT JOIN b ON b.x = a.x;
-- an automatic index on a table, a view and a subquery
SELECT a.id, c.id FROM a, c WHERE c.z = a.v || '';
SELECT a.id, s.id FROM a, (SELECT id, y FROM c WHERE z > 'c' LIMIT 9) s WHERE s.y = a.x + 6;
-- CROSS JOIN keeps the order written; a comma does not
SELECT a.id, c.id FROM a CROSS JOIN c WHERE a.id = c.y;
SELECT a.id, c.id FROM a, c WHERE a.id = c.y;
SELECT c.id, a.id FROM c CROSS JOIN a WHERE a.id = c.y;
SELECT a.id, b.id, c.id FROM c CROSS JOIN b JOIN a ON b.x = a.x WHERE c.id = b.id;
-- three tables, each order possible
SELECT a.id, b.id, c.id FROM a, b, c WHERE c.id = b.id AND b.x = a.id;
SELECT count(*) FROM a, b, c WHERE c.y = b.y;
-- an index that gives the ORDER BY is preferred when the WHERE constrains it no worse
CREATE TABLE d(id INTEGER PRIMARY KEY, k, j);
CREATE INDEX dk ON d(k DESC);
CREATE INDEX dj ON d(j);
INSERT INTO d VALUES(1,9,1),(2,0,2),(3,7,1),(4,-1,2),(5,2,1),(6,2,2);
SELECT id FROM d WHERE k >= 0 ORDER BY k;
SELECT id FROM d WHERE k >= 0 ORDER BY k DESC;
SELECT id FROM d WHERE k < 5 ORDER BY k;
SELECT id FROM d WHERE j = 1 ORDER BY k;
SELECT id FROM d WHERE k > 1 AND j = 2;
-- the index whose collation the ORDER BY names
CREATE TABLE u(id INTEGER PRIMARY KEY, z);
CREATE INDEX uz ON u(z);
CREATE INDEX uzn ON u(z COLLATE NOCASE);
INSERT INTO u VALUES(1,'b'),(2,'C'),(3,'@'),(4,'A'),(5,'a');
SELECT id FROM u WHERE z >= 'A' ORDER BY z COLLATE NOCASE;
SELECT id FROM u WHERE z >= 'A' ORDER BY z;
SELECT id FROM u WHERE z > 'a' COLLATE NOCASE;
SELECT id FROM u WHERE z = 'a';
